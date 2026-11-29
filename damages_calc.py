#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
浙江省人身损害赔偿计算器

计算依据
--------
1.《浙江省高级人民法院关于人身损害赔偿项目计算标准的指引》
2.《最高人民法院关于审理人身损害赔偿案件适用法律若干问题的解释》（2022.2.15 修正）

用法
----
    python3 damages_calc.py --demo                 # 生成示例案件 case_demo.json
    python3 damages_calc.py --init my_case.json    # 生成空白模板，改完再算
    python3 damages_calc.py case.json              # 计算并输出明细
    python3 damages_calc.py case.json --md 计算清单.md
    python3 damages_calc.py case.json --json 结果.json

设计口径（与指引条文对应）
--------------------------
医疗费      实际发生票据额 + 可确定的后续治疗费（第1条）
护理费      住院：有票据据实；无票据按私营单位年均工资÷365×天数（第5条）
            ICU 期间不计，确需额外护理的除外（第6条）
            院外：年工资×年限×护理依赖系数，或短期按日额×天数×50%（第7、9条）
交通费      同城 30 元/天 ×（门诊次数 + 住院天数）（第10条）
营养费      30 元/天 × 营养期（第12条）
住院伙食    100 元/天 × 住院天数，ICU 期间不计（鼻饲除外）（第13、14条）
误工费      年工资÷365×误工天数（第21条）；无固定收入按私营单位年均工资（第19条）
            误工时间算至定残日前一天（第20条）
残疾赔偿金  城镇居民人均可支配收入 × 赔偿年限 × 伤残赔偿指数（第23、24条）
            赔偿年限按人损解释第12条：60 岁以下 20 年，60 岁以上每增一岁减一年，75 岁以上 5 年
被扶养人    年赔偿总额 × 伤残赔偿指数 × 扶养年限，多被扶养人年额累加封顶于消费性支出，
            年限不一致分段计算（第28、32条）；父母满 60 岁按补足差额方式（第33条）
残疾器具    价格×配制次数 + 义肢价格×年维修费率×（赔偿年限－配制次数）（第17条）
丧葬费      非私营单位从业人员年平均工资 ÷ 2（第34条）
鉴定费      凭鉴定机构发票据实计列；是否在赔偿项下判付，按受诉法院口径
精神抚慰金  死亡 50,000×责任比例（下限 10,000）；伤残 (11−等级)×5,000×责任比例（下限 3,000）
            手填 mental_distress 时以填入值为准；本条为本案规则，与指引第35条「不折减」口径不同

免责：脚本只做算术，不做法律判断。标准值须按受诉法院所在地最新统计公报填写。
"""

from __future__ import annotations

import argparse
import json
import math
import sys
import unicodedata
from datetime import date, datetime
from typing import Any

# ══════════════════════════════════════════════════════════════════
# 一、指引明定的固定标准
# ══════════════════════════════════════════════════════════════════

# 精神损害抚慰金（本案规则，与指引第 35 条「单独核算不折减」口径不同）
MENTAL_DEATH = 50_000.0          # 死亡基准
MENTAL_DEATH_FLOOR = 10_000.0    # 死亡下限
MENTAL_PER_LEVEL = 5_000.0       # 伤残每级
MENTAL_DISABILITY_FLOOR = 3_000.0  # 伤残下限

TRANSPORT_PER_DAY = 30.0    # 第10条 同城就医交通费
NUTRITION_PER_DAY = 30.0    # 第12条 营养费
MEAL_PER_DAY = 100.0        # 第13条 住院伙食补助费

# 第7条 护理依赖程度系数
DEPENDENCY_RATIO = {"完全": 1.00, "大部分": 0.80, "部分": 0.50, "无": 0.00}

# 第24条 伤残赔偿附加指数
EXTRA_INDEX_SEVERE = 0.04   # 二级至五级，每增加一处
EXTRA_INDEX_MINOR = 0.02    # 六级至十级，每增加一处
EXTRA_INDEX_CAP = 0.10      # 附加指数合计上限

# 第23、28条 新标准适用起点
NEW_STANDARD_DATE = date(2021, 9, 8)


# ══════════════════════════════════════════════════════════════════
# 二、工具函数
# ══════════════════════════════════════════════════════════════════

def _date(v: Any) -> date:
    """接受 ISO 字符串或 date。"""
    if isinstance(v, date):
        return v
    if isinstance(v, str):
        return datetime.strptime(v.strip(), "%Y-%m-%d").date()
    raise ValueError(f"日期格式应为 YYYY-MM-DD：{v!r}")


def _ratio(v: Any) -> float:
    """接受 0.7 / 70 / '70%' 三种写法。"""
    if v is None:
        return 1.0
    if isinstance(v, str):
        v = v.strip()
        return float(v[:-1]) / 100 if v.endswith("%") else float(v)
    v = float(v)
    return v / 100 if v > 1 else v


def age_at(birth: date, ref: date) -> int:
    """周岁年龄。"""
    return ref.year - birth.year - ((ref.month, ref.day) < (birth.month, birth.day))


def compensation_years(age: int) -> int:
    """残疾/死亡赔偿金年限：60 岁以下 20 年；60 岁以上每增一岁减一年；75 岁以上 5 年。"""
    if age <= 60:
        return 20
    if age >= 75:
        return 5
    return 20 - (age - 60)


def disability_index(levels: list[int]) -> tuple[float, str]:
    """第24条 伤残赔偿指数。levels 为各处伤残等级（1 最重）。"""
    if not levels:
        return 0.0, "未评残"
    levels = sorted(int(x) for x in levels)
    if levels[0] == 1:
        others = "，其余等级被吸收" if len(levels) > 1 else ""
        return 1.0, f"一处一级伤残：100%{others}"

    base = (11 - levels[0]) / 10
    parts = [f"最高{levels[0]}级 基数{base:.0%}"]
    extra = 0.0
    for lv in levels[1:]:
        if lv <= 0 or lv > 10:
            raise ValueError(f"伤残等级须在 1-10 之间：{lv}")
        add = EXTRA_INDEX_SEVERE if lv <= 5 else EXTRA_INDEX_MINOR
        extra += add
        parts.append(f"{lv}级 +{add:.0%}")
    extra_capped = min(extra, EXTRA_INDEX_CAP)
    if extra > EXTRA_INDEX_CAP:
        parts.append(f"附加指数 {extra:.0%} 超上限，取 {EXTRA_INDEX_CAP:.0%}")
    total = min(base + extra_capped, 1.0)
    parts.append(f"合计{total:.0%}")
    return total, "；".join(parts)


def money(x: float) -> str:
    return f"{x:,.2f}"


def _w(s: str) -> int:
    """终端显示宽度（中日韩字符按 2 计）。"""
    return sum(2 if unicodedata.east_asian_width(ch) in "WF" else 1 for ch in s)


def pad(s: str, width: int, align: str = "left") -> str:
    gap = max(width - _w(s), 0)
    return s + " " * gap if align == "left" else " " * gap + s


def num(x: float) -> str:
    """紧凑数字，用于计算式。"""
    return f"{x:,.0f}" if abs(x - round(x)) < 1e-9 else f"{x:,.2f}"


# ══════════════════════════════════════════════════════════════════
# 三、主计算
# ══════════════════════════════════════════════════════════════════

def calculate(case: dict) -> dict:
    std = case["standards"]
    for k, label in (
        ("urban_disposable_income", "城镇居民人均可支配收入"),
        ("urban_consumption", "城镇居民人均消费性支出"),
        ("private_avg_wage", "私营单位从业人员年平均工资"),
        ("nonprivate_avg_wage", "非私营单位从业人员年平均工资"),
    ):
        if not std.get(k):
            raise SystemExit(
                f"标准值缺失：standards.{k}（{label}）。\n"
                "可直接套用内置标准：standards 取 NINGBO_2025（宁波市）或 ZHEJIANG_2025（浙江省），"
                "运行 --wizard 选 1／2 也会自动预填。")

    income_std = float(std["urban_disposable_income"])
    consume_std = float(std["urban_consumption"])
    private_wage = float(std["private_avg_wage"])
    nonprivate_wage = float(std["nonprivate_avg_wage"])

    victim = case["victim"]
    inj = _date(case["injury_date"])
    birth = _date(victim["birth_date"])

    died = bool(case.get("death", {}).get("occurred"))
    disability_date = case.get("disability_date")
    dis_date = _date(disability_date) if disability_date else None
    if died:
        ref_date = _date(case["death"]["date"])
    elif dis_date:
        ref_date = dis_date
    else:
        ref_date = inj
    age = age_at(birth, ref_date)

    warnings: list[str] = []
    items: list[dict] = []

    if case.get("demo") and not std.get("_standards_warning"):
        warnings.append("示例案件：统计标准为宁波市 2025 年度公报数值，案件要素为虚构，仅供演示。")
    if inj < NEW_STANDARD_DATE:
        warnings.append("侵权行为发生于 2021-09-08 之前，第23、28条新标准不当然适用，需按当时标准核算。")
    if age >= 60 and not died:
        warnings.append(f"受害人 {age} 周岁，残疾赔偿金按 {compensation_years(age)} 年计算（人损解释第12条）。")
    if std.get("_standards_warning"):
        warnings.append(str(std["_standards_warning"]))

    no = 0

    def add(name: str, formula: str, amount: float, note: str = "") -> None:
        nonlocal no
        no += 1
        items.append({"no": no, "name": name, "formula": formula, "amount": round(amount, 2), "note": note})

    # —— 1. 医疗费（第1、2、3、4条）——
    med = case.get("medical", {})
    med_paid = float(med.get("paid", 0) or 0)
    med_deducted = float(med.get("deducted", 0) or 0)
    med_future = float(med.get("future", 0) or 0)
    if med_paid:
        note = []
        if med_deducted:
            note.append("不必要、不合理用药应予核减（第2条）")
        if med.get("insurance_covered"):
            note.append("社保/商业险已报销部分不影响向赔偿义务人主张（第3、4条）")
        formula = f"票据 {num(med_paid)}" + (f" − 核减 {num(med_deducted)}" if med_deducted else "")
        add("医疗费", formula, med_paid - med_deducted, "；".join(note))
    if med_future:
        add("后续治疗费", f"可确定必然发生 {num(med_future)}", med_future,
            "限于医疗证明或鉴定意见能确定必然发生且金额确定的项目（第1条）")

    # —— 2. 误工费（第18-22条）——
    work = case.get("lost_work", {})
    if work.get("claim", True):
        days = work.get("days")
        if days is None:
            if dis_date:
                days = (dis_date - inj).days  # 至定残日前一天
            else:
                warnings.append("未填误工天数且无定残日，误工费按 0 计，请补充。")
                days = 0
        days = int(days)
        annual = work.get("annual_income")
        if annual:
            annual = float(annual)
            src = f"年收入 {num(annual)}"
            if not work.get("direct_evidence", True):
                warnings.append("仅有单位收入证明、无工资单/银行流水且对方有异议的，按无固定收入处理（第18条）。")
        else:
            annual = private_wage
            src = f"私营单位年均工资 {num(private_wage)}"
        amount = annual / 365 * days
        note = "误工时间以鉴定意见为准；因伤致残算至定残日前一天（第20条）" if dis_date else ""
        if age >= 60:
            note = (note + "；" if note else "") + "60 周岁以上须举证仍从事劳动且收入减损（第22条）"
        add("误工费", f"{src} ÷ 365 × {days} 天", amount, note)

    # —— 3. 护理费（第5-9条）——
    nursing = case.get("nursing", {})
    icu_days = int(case.get("hospital", {}).get("icu_days", 0) or 0)
    hosp_days = int(case.get("hospital", {}).get("days", 0) or 0)
    icu_extra_nursing = bool(case.get("hospital", {}).get("icu_extra_nursing"))

    in_hosp = nursing.get("hospital", {})
    if in_hosp.get("claim", True) and hosp_days > 0:
        n_days = in_hosp.get("days")
        n_days = int(n_days) if n_days is not None else max(hosp_days - (0 if icu_extra_nursing else icu_days), 0)
        amount_paid = in_hosp.get("amount")
        if amount_paid:
            add("护理费（住院）", f"支出凭据 {num(float(amount_paid))}", float(amount_paid),
                "须核对未明显高于市场价（第5条）")
        elif n_days > 0:
            add("护理费（住院）", f"私营年均工资 {num(private_wage)} ÷ 365 × {n_days} 天",
                private_wage / 365 * n_days,
                "无支出凭据时按私营单位年均工资计（第5条）" + ("；已扣除 ICU 天数（第6条）" if icu_days and not icu_extra_nursing else ""))

    out_hosp = nursing.get("after_discharge", {})
    if out_hosp.get("claim") and died:
        warnings.append("死亡案件不存在院外护理费，nursing.after_discharge 已忽略；如需主张死亡前的院外护理，请按短期护理另行说明。")
    elif out_hosp.get("claim"):
        dep = str(out_hosp.get("dependency", "部分"))
        coeff = DEPENDENCY_RATIO.get(dep)
        if coeff is None:
            raise SystemExit(f"护理依赖程度须为 {list(DEPENDENCY_RATIO)}：{dep}")
        mode = out_hosp.get("mode", "long")
        if mode == "short":
            d = int(out_hosp.get("days", 0) or 0)
            coeff = DEPENDENCY_RATIO["部分"]  # 出院后短期护理按部分依赖
            add("护理费（院外·短期）", f"年工资 {num(private_wage)} ÷ 365 × {d} 天 × 50%",
                private_wage / 365 * d * coeff, "出院后仅需短期护理按部分护理依赖计算（第7条）")
        else:
            yrs = float(out_hosp.get("years", 5) or 5)
            if dep == "完全" or age >= 75:
                yrs = 5.0
                note = "完全护理依赖或 75 周岁以上暂按 5 年（第9条），期满可另行主张"
            else:
                note = "护理期限按年龄、健康状况确定（第9条）；满 5 年可另行主张"
            add("护理费（院外）", f"年工资 {num(private_wage)} × {num(yrs)} 年 × {coeff:.0%}",
                private_wage * yrs * coeff, note)

    # —— 4. 交通费（第10、11条）——
    trans = case.get("transport", {})
    visits = int(trans.get("outpatient_visits", 0) or 0)
    if trans.get("claim", True):
        local_days = visits + hosp_days
        if local_days:
            add("交通费（同城）", f"30 元 ×（门诊 {visits} 次 + 住院 {hosp_days} 天）",
                TRANSPORT_PER_DAY * local_days, "第10条")
        far = float(trans.get("long_distance", 0) or 0)
        if far:
            add("交通费（外地）", f"正式票据 {num(far)}", far,
                "不得超过受诉法院所在地国家机关一般工作人员出差标准（第11条）")
            if trans.get("lodging"):
                add("住宿费（外地）", f"正式票据 {num(float(trans['lodging']))}", float(trans["lodging"]),
                    "同上，不超差旅标准（第11条）")

    # —— 5. 营养费、住院伙食补助费（第12-14条）——
    nutrition_days = case.get("nutrition_days")
    if nutrition_days is None:
        nutrition_days = max(hosp_days - (0 if case.get("hospital", {}).get("nasal_feeding") else icu_days), 0)
    nutrition_days = int(nutrition_days)
    if nutrition_days:
        add("营养费", f"30 元 × {nutrition_days} 天", NUTRITION_PER_DAY * nutrition_days,
            "营养期参照鉴定或医疗机构意见（第12条）")

    meal_days = max(hosp_days - (0 if case.get("hospital", {}).get("nasal_feeding") else icu_days), 0)
    if meal_days:
        add("住院伙食补助费", f"100 元 × {meal_days} 天", MEAL_PER_DAY * meal_days,
            "ICU 期间不计，鼻饲进食除外（第14条）")

    # —— 6. 残疾赔偿金 / 死亡赔偿金（第23-27条）——
    years = compensation_years(age)
    dis_amount = 0.0
    index = 0.0
    if died:
        dis_amount = income_std * years
        add("死亡赔偿金", f"城镇居民人均可支配收入 {num(income_std)} × {years} 年",
            dis_amount, f"受害人 {age} 周岁；权利人为近亲属，非遗产（第27条）")
        index = 1.0
    else:
        idx, detail = disability_index(case.get("disability_levels", []) or [])
        index = idx
        if idx > 0:
            dis_amount = income_std * years * idx
            add("残疾赔偿金", f"{num(income_std)} × {years} 年 × {idx:.0%}", dis_amount,
                f"{detail}；{age} 周岁")

    # —— 7. 被扶养人生活费（第28-33条）——
    deps_in = case.get("dependents", []) or []
    dep_total = 0.0
    if deps_in and (died or index > 0):
        rows = []
        for d in deps_in:
            dbirth = _date(d["birth_date"])
            dage = age_at(dbirth, inj)  # 人数与年限以侵权行为发生时为准（第30条）
            if dage < 18:
                dy = 18 - dage
                kind = f"未成年 {dage} 周岁，至 18 周岁"
            else:
                dy = compensation_years(dage)
                kind = f"{dage} 周岁"
            dy = min(dy, years)  # 与残疾/死亡赔偿金年限不一致时取短（第31条）
            n = max(int(d.get("supporters", 1) or 1), 1)
            if d.get("top_up"):  # 父母满 60 周岁，补足差额（第33条）
                inc = float(d.get("annual_income", 0) or 0)
                annual = max(consume_std - inc, 0.0) / n
                desc = f"消费性支出 {num(consume_std)} 与稳定收入 {num(inc)} 差额 ÷ {n} 人"
            else:
                annual = consume_std / n
                desc = f"消费性支出 {num(consume_std)} ÷ 扶养人 {n} 人"
            rows.append({"name": d.get("name", "被扶养人"), "years": float(dy),
                         "annual": annual, "desc": desc, "kind": kind})

        # 多个被扶养人年限不一致，分段计算，年额累加封顶于消费性支出
        cuts = sorted({0.0} | {r["years"] for r in rows if r["years"] > 0})
        seg_notes, total = [], 0.0
        for i in range(len(cuts) - 1):
            a, b = cuts[i], cuts[i + 1]
            active = [r for r in rows if r["years"] > a]
            raw = sum(r["annual"] for r in active)
            scale = min(1.0, consume_std / raw) if raw > consume_std else 1.0
            seg = raw * scale * (b - a)
            total += seg
            seg_notes.append(f"{num(a)}-{num(b)}年 年额{num(raw * scale)}×{num(b - a)}年={num(seg)}")
        dep_total = total * index
        detail_rows = "；".join(f"{r['name']}（{r['kind']}，{r['years']:g}年，{r['desc']}）" for r in rows)
        add("被扶养人生活费",
            f"[{' / '.join(seg_notes)}] × 伤残指数 {index:.0%}",
            dep_total,
            f"{detail_rows}。计入{'死亡' if died else '残疾'}赔偿金（第29条）")

    # —— 8. 残疾辅助器具费（第15-17条）——
    aids = case.get("assistive_devices", []) or []
    for a in aids:
        price = float(a.get("price", 0) or 0)
        life = float(a.get("service_life", 0) or 0)
        if price <= 0 or life <= 0:
            continue
        comp = a.get("comp_years")
        if comp is None:
            comp = (18 - age) + 20 if age < 18 else years  # 第16条
        comp = float(comp)
        times = math.ceil(comp / life)  # 第17条(4)：商有余数则+1
        cost = price * times
        remark = f"价格 {num(price)} × 配置 {times} 次"
        if a.get("prosthesis") and a.get("maintenance_rate"):
            rate = _ratio(a["maintenance_rate"])
            maint = price * rate * max(comp - times, 0)
            cost += maint
            remark += f"；维修 {num(price)}×{rate:.0%}×({num(comp)}-{times})={num(maint)}"
        add(f"残疾辅助器具费（{a.get('name', '器具')}）", remark, cost,
            f"国产普及型，配制年限 {num(comp)} 年，使用年限 {num(life)} 年（第15-17条）")

    # —— 9. 丧葬费（第34条）——
    if died:
        funeral = nonprivate_wage / 2
        add("丧葬费", f"非私营单位年均工资 {num(nonprivate_wage)} ÷ 2", funeral,
            "按 6 个月计；亲属办理丧葬的交通、住宿、误工不再另计（第34条）")

    # —— 10. 鉴定费（据实）——
    appraisal = float(case.get("appraisal_fee", 0) or 0)
    if appraisal:
        add("鉴定费", f"鉴定机构发票 {num(appraisal)}", appraisal,
            "为确定伤残等级、误工/护理/营养期支出的鉴定费用，凭票据实计列；"
            "部分法院按诉讼费用负担规则处理、不在赔偿项下判付，主张前先确认受诉法院口径")

    # —— 11. 汇总 ——
    subtotal = sum(i["amount"] for i in items)
    liability = _ratio(case.get("liability_ratio", 1.0))
    liable = subtotal * liability

    # 精神损害抚慰金：先定 100% 责任下的全额基数，再乘责任比例并适用下限
    #   死亡 50,000；残疾 (11 − 最高等级) × 5,000；手填 mental_distress 时为该数额
    mental_in = case.get("mental_distress")
    if mental_in:
        mental_full = float(mental_in)
        mental_base = f"手填 {num(mental_full)}"
    elif died:
        mental_full = MENTAL_DEATH
        mental_base = f"死亡基准 {num(MENTAL_DEATH)}"
    elif case.get("disability_levels"):
        lv = min(int(x) for x in case["disability_levels"])
        mental_full = (11 - lv) * MENTAL_PER_LEVEL
        mental_base = f"(11 − 最高{lv}级) × {num(MENTAL_PER_LEVEL)}"
    else:
        mental_full = 0.0
        mental_base = "未死亡且未评残，不计"

    if mental_full:
        floor = MENTAL_DEATH_FLOOR if died else MENTAL_DISABILITY_FLOOR
        raw = mental_full * liability
        mental = max(raw, floor)
        if liability >= 1:
            mental_formula = f"{mental_base} = {num(mental)}"
            mental_note = "按 100% 责任计；分档金额见下方预估表"
        else:
            mental_formula = f"{mental_base} × 责任比例 {liability:.0%} = {num(raw)}"
            if raw < floor:
                mental_formula += f"，低于下限，取 {num(floor)}元"
            mental_note = ("本案规则：精神抚慰金乘以责任比例并适用下限（死亡 1 万、伤残 3 千）；"
                           "与指引第 35 条「单独核算、不折减」口径不同")
    else:
        mental, floor = 0.0, 0.0
        mental_formula, mental_note = "未死亡且未评残，不计", ""

    # 责任比例分档预估（10%—100%，每 10% 一档）
    #   医疗费欠费：医院尚未结清、须从赔偿款中先行支付的金额（不随责任比例变动）
    arrears = float(case.get("medical_arrears", 0) or 0)
    estimate = []
    for _p in range(10, 101, 10):
        rt = _p / 100
        mat = round(subtotal * rt, 2)
        men = round(max(mental_full * rt, floor), 2) if mental_full else 0.0
        tot = round(mat + men, 2)
        estimate.append({"ratio": rt, "subtotal": round(subtotal, 2),
                         "material": mat, "mental": men, "total": tot,
                         "arrears": round(arrears, 2),
                         "net": round(max(tot - arrears, 0), 2)})

    total = liable + mental

    seen: set[str] = set()
    warnings = [w for w in warnings if not (w in seen or seen.add(w))]

    return {
        "items": items,
        "subtotal": round(subtotal, 2),
        "liability_ratio": liability,
        "liable": round(liable, 2),
        "mental": round(mental, 2),
        "mental_full": round(mental_full, 2),
        "medical_arrears": round(arrears, 2),
        "net_total": round(max(total - arrears, 0), 2),
        "estimate": estimate,
        "mental_formula": mental_formula,
        "mental_note": mental_note,
        "total": round(total, 2),
        "warnings": warnings,
        "meta": {
            "victim_age": age,
            "ref_date": ref_date.isoformat(),
            "years": years,
            "disability_index": index,
            "standards": std,
        },
    }


# ══════════════════════════════════════════════════════════════════
# 四、输出
# ══════════════════════════════════════════════════════════════════

def render_estimate_text(r: dict) -> list:
    """责任比例 10%—100% 的赔偿预估表（文本）"""
    arr = r.get("medical_arrears", 0.0)
    out = ["赔偿预估（按责任比例 10%—100%）", "─" * 108]
    out.append(pad("物质损失合计", 16, "right") + pad("责任比例", 10, "right")
               + pad("物质损失", 16, "right") + pad("精神抚慰金", 14, "right")
               + pad("赔偿总额", 16, "right") + pad("医疗费欠费", 13, "right")
               + pad("实际支付", 16, "right") + "  较上一档增加")
    prev = None
    for e in r["estimate"]:
        step = "" if prev is None else money(round(e["net"] - prev, 2))
        prev = e["net"]
        out.append(pad(money(e["subtotal"]), 16, "right") + pad(f"{e['ratio']:.0%}", 10, "right")
                   + pad(money(e["material"]), 16, "right") + pad(money(e["mental"]), 14, "right")
                   + pad(money(e["total"]), 16, "right") + pad(money(e["arrears"]), 13, "right")
                   + pad(money(e["net"]), 16, "right") + "  " + step)
    out.append("─" * 108)
    out.append("说明：物质损失合计为 100% 责任口径（全表同值）；物质损失按比例线性折算；精神抚慰金同时乘比例，适用下限（死亡 1 万、伤残 3 千）。")
    out.append(f"　　「实际支付」＝赔偿总额−医疗费欠费（{money(arr)} 元，取自案件 medical_arrears，"
               "不随责任比例变动；欠费超过赔偿总额时计 0）。")
    return out


def render_estimate_md(r: dict) -> list:
    """责任比例 10%—100% 的赔偿预估表（Markdown）"""
    arr = r.get("medical_arrears", 0.0)
    lines = ["", "## 赔偿预估（按责任比例 10%—100%）", "",
             "| 物质损失合计 | 责任比例 | 物质损失 | 精神抚慰金 | 赔偿总额 | 医疗费欠费 | 实际支付赔偿金额 | 较上一档增加 |",
             "| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |"]
    prev = None
    for e in r["estimate"]:
        step = "—" if prev is None else money(round(e["net"] - prev, 2))
        prev = e["net"]
        lines.append(f"| {money(e['subtotal'])} | {e['ratio']:.0%} | {money(e['material'])} | {money(e['mental'])} "
                     f"| **{money(e['total'])}** | {money(e['arrears'])} "
                     f"| **{money(e['net'])}** | {step} |")
    lines.append("")
    lines.append("> 「物质损失合计」为 100% 责任口径的损失总额（全表同值，含被扶养人生活费与鉴定费）；物质损失按责任比例线性折算；"
                 "精神抚慰金同时乘责任比例，并适用下限（死亡 1 万元、伤残 3 千元）。"
                 f"「实际支付赔偿金额」＝赔偿总额−医疗费欠费 {money(arr)} 元"
                 "（该欠费为医院尚未结清、须从赔偿款中先行支付的金额，不随责任比例变动；欠费超过赔偿总额时计 0）。"
                 "本表供调解报价与预案参考，实际责任比例由法院认定。")
    return lines


def render_text(r: dict, title: str = "人身损害赔偿计算") -> str:
    m = r["meta"]
    s = m["standards"]
    w_item, w_amt = 26, 16
    out = []
    out.append(f"【{title}】")
    out.append(f"标准：{s.get('region', '未填')} {s.get('year', '未填')} 年度")
    out.append(f"受害人：{m['victim_age']} 周岁（基准日 {m['ref_date']}）　赔偿年限 {m['years']} 年"
               f"　伤残赔偿指数 {m['disability_index']:.0%}")
    out.append("─" * 92)
    out.append(pad("序号", 5) + pad("项目", w_item) + pad("金额（元）", w_amt, "right") + "  计算式")
    out.append("─" * 92)
    for i in r["items"]:
        out.append(pad(str(i["no"]), 5) + pad(i["name"], w_item)
                   + pad(money(i["amount"]), w_amt, "right") + "  " + i["formula"])
        if i["note"]:
            out.append(" " * 5 + pad("", w_item) + pad("", w_amt) + "  └ " + i["note"])
    out.append("─" * 92)
    out.append(pad("物质损失合计", w_item + 5) + pad(money(r["subtotal"]), w_amt, "right"))
    if r["liability_ratio"] < 1:
        out.append(pad(f"× 责任比例 {r['liability_ratio']:.0%}", w_item + 5)
                   + pad(money(r["liable"]), w_amt, "right"))
    if r["mental"]:
        lbl = "精神损害抚慰金" if r["liability_ratio"] >= 1 else "精神损害抚慰金（已折减）"
        out.append(pad(lbl, w_item + 5) + pad(money(r["mental"]), w_amt, "right")
                   + "  " + r.get("mental_formula", ""))
    out.append(pad("赔偿总额", w_item + 5) + pad(money(r["total"]), w_amt, "right"))
    out.append("")
    out += render_estimate_text(r)
    if r["warnings"]:
        out.append("")
        out.append("提示：")
        for w in r["warnings"]:
            out.append(f"  · {w}")
    out.append("")
    out.append("依据：《浙江省高级人民法院关于人身损害赔偿项目计算标准的指引》")
    return "\n".join(out)


def render_md(r: dict, title: str = "人身损害赔偿计算清单") -> str:
    m = r["meta"]
    s = m["standards"]
    lines = [
        f"# {title}",
        "",
        f"- 地区：{s.get('region', '未填')}　　标准年度：{s.get('year', '未填')}",
        f"- 受害人年龄：{m['victim_age']} 周岁（基准日 {m['ref_date']}）",
        f"- 赔偿年限：{m['years']} 年　　伤残赔偿指数：{m['disability_index']:.0%}",
        "",
        "| 序号 | 项目 | 金额（元） | 计算式 |",
        "| --- | --- | ---: | --- |",
    ]
    for i in r["items"]:
        formula = i["formula"] + (f"。{i['note']}" if i["note"] else "")
        lines.append(f"| {i['no']} | {i['name']} | {money(i['amount'])} | {formula} |")
    lines.append(f"|  | **物质损失合计** | **{money(r['subtotal'])}** |  |")
    if r["liability_ratio"] < 1:
        lines.append(f"|  | 按责任比例 {r['liability_ratio']:.0%} | {money(r['liable'])} | {money(r['subtotal'])}×{r['liability_ratio']:.0%} |")
    if r["mental"]:
        lbl = "精神损害抚慰金" if r["liability_ratio"] >= 1 else "精神损害抚慰金（已折减）"
        lines.append(f"|  | {lbl} | {money(r['mental'])} | {r.get('mental_formula', '')} |")
    lines.append(f"|  | **赔偿总额** | **{money(r['total'])}** |  |")
    lines += render_estimate_md(r)
    if r["warnings"]:
        lines += ["", "## 提示", ""]
        lines += [f"- {w}" for w in r["warnings"]]
    lines += ["", "> 依据：《浙江省高级人民法院关于人身损害赔偿项目计算标准的指引》。标准值以统计公报为准。"]
    return "\n".join(lines)


# ══════════════════════════════════════════════════════════════════
# 五、模板与示例
# ══════════════════════════════════════════════════════════════════

TEMPLATE: dict = {
    "_说明": "所有日期用 YYYY-MM-DD；不主张的项目把 claim 设 false 或金额留 0；standards 四项必须按统计公报填写。",
    "case_name": "某某诉某某人身损害赔偿纠纷",
    "demo": False,
    "injury_date": "2024-05-01",
    "disability_date": "2024-12-20",
    "victim": {"birth_date": "1980-01-01", "occupation": "职员"},
    "hospital": {"days": 30, "icu_days": 0, "icu_extra_nursing": False, "nasal_feeding": False},
    "medical": {"paid": 0, "future": 0, "deducted": 0, "insurance_covered": False},
    "lost_work": {"claim": True, "days": None, "annual_income": None, "direct_evidence": True},
    "nursing": {
        "hospital": {"claim": True, "days": None, "amount": None},
        "after_discharge": {"claim": True, "mode": "long", "years": 5, "days": 0, "dependency": "部分"},
    },
    "transport": {"claim": True, "outpatient_visits": 0, "long_distance": 0, "lodging": 0},
    "nutrition_days": None,
    "disability_levels": [10],
    "dependents": [],
    "assistive_devices": [],
    "death": {"occurred": False, "date": None},
    "appraisal_fee": 0,
    "mental_distress": None,
    "medical_arrears": 0,
    "liability_ratio": "100%",
    "standards": {
        "region": "浙江省宁波市",
        "year": 2025,
        "urban_disposable_income": 86088,
        "urban_consumption": 55546,
        "private_avg_wage": 85217,
        "nonprivate_avg_wage": 142105,
        "_standards_warning": "统计标准已按宁波市 2025 年度公报预填；受诉法院在其他省份或跨年度开庭时，须替换为对应公报数值（可查 REGIONAL_2025）。",
    },
}

DEMO: dict = json.loads(json.dumps(TEMPLATE))
DEMO.update({
    "_说明": "示例数据，仅演示口径，金额无意义。",
    "demo": True,
    "injury_date": "2024-03-10",
    "disability_date": "2024-11-20",
    "victim": {"birth_date": "1969-06-15", "occupation": "个体经营"},
    "hospital": {"days": 45, "icu_days": 7, "icu_extra_nursing": False, "nasal_feeding": False},
    "medical": {"paid": 186000, "future": 12000, "deducted": 6000, "insurance_covered": True},
    "lost_work": {"claim": True, "days": None, "annual_income": None, "direct_evidence": True},
    "nursing": {
        "hospital": {"claim": True, "days": None, "amount": None},
        "after_discharge": {"claim": True, "mode": "long", "years": 5, "days": 0, "dependency": "部分"},
    },
    "transport": {"claim": True, "outpatient_visits": 12, "long_distance": 0, "lodging": 0},
    "disability_levels": [8, 10, 10],
    "dependents": [
        {"name": "母亲", "birth_date": "1948-02-01", "supporters": 2, "top_up": True, "annual_income": 24000},
        {"name": "女儿", "birth_date": "2012-09-01", "supporters": 2},
    ],
    "assistive_devices": [],
    "mental_distress": None,
    "medical_arrears": 0,
    "liability_ratio": "100%",
})
# ── 2025 年度统计标准（2026 年适用）────────────────────────────────
# 地区 →（城镇居民人均可支配收入、城镇居民人均消费支出、非私营单位年均工资、私营单位年均工资）
# 收入/消费取各省 2025 年统计公报（城镇口径）；工资取《中国统计年鉴 2026》
REGIONAL_2025 = {
    "宁波市": (86088, 55546, 142105, 85217),
    "浙江省": (81649, 53223, 141902, 80384),
    "北京市": (96292, 54122, 232740, 110514),
    "天津市": (60099, 39693, 149507, 75180),
    "河北省": (47544, 30522, 102088, 53949),
    "山西省": (44649, 27339, 101538, 52113),
    "内蒙古自治区": (52829, 34183, 117113, 60256),
    "辽宁省": (50057, 31428, 103673, 57008),
    "吉林省": (40817, 29745, 102963, 52212),
    "黑龙江省": (39901, 28666, 104712, 49466),
    "上海市": (96842, 57076, 250196, 116375),
    "江苏省": (68956, 43917, 134969, 79868),
    "安徽省": (51737, 30539, 109374, 62079),
    "福建省": (61437, 41729, 116510, 70581),
    "江西省": (49580, 30249, 99446, 57223),
    "山东省": (56444, 32561, 112857, 61984),
    "河南省": (43926, 27319, 91023, 52941),
    "湖北省": (49164, 33376, 114094, 62297),
    "湖南省": (53369, 33678, 102468, 60679),
    "广东省": (63974, 42726, 143284, 83930),
    "广西壮族自治区": (44793, 27163, 100818, 53615),
    "海南省": (45829, 32651, 120853, 66074),
    "重庆市": (51854, 32764, 121162, 66197),
    "四川省": (49428, 32181, 115697, 63838),
    "贵州省": (46289, 29434, 108193, 58092),
    "云南省": (46699, 30689, 113558, 55363),
    "西藏自治区": (58794, 33281, 165649, 81618),
    "陕西省": (49053, 29807, 116605, 59774),
    "甘肃省": (43910, 29052, 107376, 53088),
    "青海省": (43879, 27586, 127551, 59012),
    "宁夏回族自治区": (46593, 29686, 125972, 63173),
    "新疆维吾尔自治区": (45106, 29702, 120806, 66446),
    "大连市": (58441, 38669, 103673, 57008),
    "青岛市": (71703, 42391, 112857, 61984),
    "厦门市": (79719, 52326, 116510, 70581),
    "深圳市": (84945, 53548, 143284, 83930),
}


def standards_for(region: str):
    """按地区名取统计标准字典；未收录的地区返回 None（须手工填四项）。"""
    hit = REGIONAL_2025.get(str(region).strip())
    if not hit:
        return None
    inc, con, nonp, priv = hit
    return {"region": str(region).strip(), "year": 2025,
            "urban_disposable_income": inc, "urban_consumption": con,
            "private_avg_wage": priv, "nonprivate_avg_wage": nonp}


# 常用地区的具名常量（其余地区用 standards_for 取）
NINGBO_2025 = standards_for("宁波市")
ZHEJIANG_2025 = standards_for("浙江省")
STANDARDS = {k: standards_for(k) for k in ("宁波市", "浙江省")}

DEMO["standards"] = dict(NINGBO_2025)


def write_json(path: str, data: dict) -> None:
    with open(path, "w", encoding="utf-8") as f:
        json.dump(data, f, ensure_ascii=False, indent=2)
    print(f"已写入 {path}")


def _ask(prompt: str, default: Any = None, cast=str) -> Any:
    tip = prompt + (f"〔{default}〕" if default not in (None, "") else "〔空〕")
    while True:
        try:
            raw = input(tip + "：").strip()
        except EOFError:
            return default
        if raw == "":
            return default
        if raw in ("-", "无"):
            return None
        try:
            return cast(raw)
        except (ValueError, TypeError):
            print("  格式不对，重来")


def _ask_bool(prompt: str, default: bool = False) -> bool:
    v = _ask(prompt + "（y/n）", "y" if default else "n")
    return str(v).strip().lower().startswith("y")


def wizard() -> dict:
    """交互式录入。直接回车取默认值；时间/金额留空表示不主张。"""
    c = json.loads(json.dumps(TEMPLATE))
    c.pop("_说明", None)
    print("逐项回车录入，方括号内为默认值，直接回车即取默认。\n")

    c["case_name"] = _ask("案件名称", c["case_name"])
    std = c["standards"]
    std.pop("_standards_warning", None)
    print("适用赔偿标准地区：输入地区名（如「宁波市」「浙江省」「北京市」）；"
          "输入 list 列出全部 36 个地区；直接回车默认宁波市")
    while True:
        pick = str(_ask("受诉法院所在地", "宁波市")).strip()
        if pick.lower() == "list":
            print("　" + "、".join(REGIONAL_2025))
            continue
        break
    preset = standards_for(pick)
    if preset:
        std.update(preset)
    else:
        std["region"] = pick or std["region"]
    std["year"] = _ask("标准年度", std["year"], int)
    print("以下四项" + ("已按所选地区预填，直接回车即可" if preset else "须按受诉法院所在地统计公报填写"))
    for key, label in (
        ("urban_disposable_income", "城镇居民人均可支配收入（元/年）"),
        ("urban_consumption", "城镇居民人均消费性支出（元/年）"),
        ("private_avg_wage", "私营单位从业人员年平均工资（元/年）"),
        ("nonprivate_avg_wage", "非私营单位从业人员年平均工资（元/年）"),
    ):
        std[key] = _ask(label, preset[key] if preset else 0, float)

    c["injury_date"] = _ask("侵权行为发生日 YYYY-MM-DD", c["injury_date"])
    c["victim"]["birth_date"] = _ask("受害人出生日期 YYYY-MM-DD", c["victim"]["birth_date"])

    died = _ask_bool("受害人是否死亡", False)
    c["death"]["occurred"] = died
    if died:
        c["death"]["date"] = _ask("死亡日期 YYYY-MM-DD", c["injury_date"])
        c["disability_levels"] = []
    else:
        c["disability_date"] = _ask("定残日 YYYY-MM-DD（未定残留空）", None)
        levels = _ask("伤残等级，多处用逗号分隔（如 8,10,10；未评残留空）", "")
        c["disability_levels"] = [int(x) for x in str(levels).replace("，", ",").split(",") if x.strip()]

    hosp = c["hospital"]
    hosp["days"] = _ask("住院天数", 0, int)
    hosp["icu_days"] = _ask("其中 ICU 天数", 0, int)
    if hosp["icu_days"]:
        hosp["nasal_feeding"] = _ask_bool("ICU 期间是否鼻饲进食", False)
        hosp["icu_extra_nursing"] = _ask_bool("ICU 期间是否确需额外护理", False)

    med = c["medical"]
    med["paid"] = _ask("医疗费票据金额", 0, float)
    med["deducted"] = _ask("拟核减的不必要不合理用药", 0, float)
    med["future"] = _ask("可确定的后续治疗费", 0, float)
    med["insurance_covered"] = _ask_bool("医疗费是否已由社保或商业险报销", False)

    work = c["lost_work"]
    work["claim"] = _ask_bool("是否主张误工费", True)
    if work["claim"]:
        work["days"] = _ask("误工天数（留空=算至定残日前一天）", None, int)
        work["annual_income"] = _ask("年收入（留空=按私营单位年均工资）", None, float)
        work["direct_evidence"] = _ask_bool("是否有工资单、银行流水等直接证据", True)

    nursing = c["nursing"]
    nursing["hospital"]["claim"] = _ask_bool("是否主张住院期间护理费", hosp["days"] > 0)
    nursing["hospital"]["amount"] = _ask("住院护理实际支出（有票据填金额，无票据留空）", None, float)
    nursing["after_discharge"]["claim"] = _ask_bool("是否主张出院后护理费", False)
    if nursing["after_discharge"]["claim"]:
        nursing["after_discharge"]["mode"] = _ask("长期护理填 long，短期护理填 short", "long")
        nursing["after_discharge"]["dependency"] = _ask("护理依赖程度（完全/大部分/部分）", "部分")
        if nursing["after_discharge"]["mode"] == "short":
            nursing["after_discharge"]["days"] = _ask("短期护理天数", 0, int)
        elif _ask_bool("是否直接采用 5 年（完全依赖或 75 周岁以上）", True):
            nursing["after_discharge"]["years"] = 5
        else:
            nursing["after_discharge"]["years"] = _ask("护理年限", 5, float)

    trans = c["transport"]
    trans["outpatient_visits"] = _ask("门诊次数", 0, int)
    trans["long_distance"] = _ask("外地就医交通费票据金额", 0, float)
    trans["lodging"] = _ask("外地住宿费票据金额", 0, float)

    c["nutrition_days"] = _ask("营养期天数（留空=住院天数扣 ICU）", None, int)

    n_dep = _ask("被扶养人人数", 0, int) or 0
    deps = []
    for k in range(int(n_dep)):
        print(f"-- 第 {k + 1} 位被扶养人")
        d: dict[str, Any] = {
            "name": _ask("称谓", "被扶养人"),
            "birth_date": _ask("出生日期 YYYY-MM-DD", ""),
            "supporters": _ask("扶养人数（含受害人）", 1, int),
        }
        if _ask_bool("是否年满 60 周岁、收入不足的父母（按补足差额计算）", False):
            d["top_up"] = True
            d["annual_income"] = _ask("其年养老金、退休金等稳定收入", 0, float)
        deps.append(d)
    c["dependents"] = deps

    n_aid = _ask("残疾辅助器具项数", 0, int) or 0
    aids = []
    for k in range(int(n_aid)):
        print(f"-- 第 {k + 1} 项器具")
        a: dict[str, Any] = {
            "name": _ask("器具名称", "器具"),
            "price": _ask("单价（国产普及型）", 0, float),
            "service_life": _ask("使用年限", 0, float),
        }
        if _ask_bool("是否为义肢（计维修费）", False):
            a["prosthesis"] = True
            a["maintenance_rate"] = _ask("年维修费率（如 8%）", "8%")
        aids.append(a)
    c["assistive_devices"] = aids

    c["mental_distress"] = _ask("精神损害抚慰金", 0, float)
    c["liability_ratio"] = _ask("被告责任比例（如 70%）", "100%")
    return c


# ══════════════════════════════════════════════════════════════════
# 六、入口
# ══════════════════════════════════════════════════════════════════

def main() -> None:
    ap = argparse.ArgumentParser(description="浙江省人身损害赔偿计算器")
    ap.add_argument("case", nargs="?", help="案件 JSON 文件")
    ap.add_argument("--demo", action="store_true", help="生成示例案件 case_demo.json")
    ap.add_argument("--init", metavar="PATH", help="生成空白模板")
    ap.add_argument("--wizard", action="store_true", help="交互式录入案件后计算")
    ap.add_argument("--save", metavar="PATH", help="把本次录入的案件另存为 JSON")
    ap.add_argument("--md", metavar="PATH", help="另存 Markdown 计算清单")
    ap.add_argument("--json", dest="json_out", metavar="PATH", help="另存计算结果 JSON")
    args = ap.parse_args()

    if args.init:
        write_json(args.init, TEMPLATE)
        return
    if args.demo:
        write_json("case_demo.json", DEMO)
        return

    if args.wizard:
        case = wizard()
        if args.save:
            write_json(args.save, case)
    elif args.case:
        with open(args.case, encoding="utf-8") as f:
            case = json.load(f)
    else:
        ap.print_help()
        sys.exit(1)

    r = calculate(case)
    title = case.get("case_name") or "人身损害赔偿计算"
    print()
    print(render_text(r, title))

    if args.md:
        with open(args.md, "w", encoding="utf-8") as f:
            f.write(render_md(r, title))
        print(f"\n已写入 {args.md}")
    if args.json_out:
        write_json(args.json_out, r)


if __name__ == "__main__":
    main()

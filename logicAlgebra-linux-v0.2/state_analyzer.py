"""状态转换图分析模块

分析时序逻辑电路的状态转换图，验证合理性并生成驱动方程。
"""

from simplifier import _find_prime_implicants, _minimal_cover, _sop_to_expr


def _int_from_bit_str(bit_str: str) -> int:
    """二进制字符串 → 整数"""
    return int(bit_str, 2)


def validate(states: dict, transitions: dict) -> tuple:
    """
    验证状态转换图的合理性。

    参数
    ----
    states: {state_id: binary_value_str}，如 {'s0': '0000', 's1': '0001'}
    transitions: {from_id: to_id}，每个状态有且仅有一个转移

    返回
    ----
    (valid: bool, errors: list[str], warnings: list[str])
    """
    errors = []
    warnings = []

    all_ids = set(states.keys())

    if not all_ids:
        return False, ['状态图为空'], []

    n_vars = len(next(iter(states.values())))
    expected_states = 1 << n_vars

    # 1) 每个转移的目标必须存在
    for from_id, to_id in transitions.items():
        if from_id not in all_ids:
            errors.append(f"状态 {from_id} 不存在")
        if to_id not in all_ids:
            errors.append(f"状态 {to_id} 不存在")

    # 2) 每个状态必须有且仅有一个转移
    for sid in all_ids:
        if sid not in transitions:
            errors.append(f"状态 {states[sid]} 没有指向任何状态")

    if errors:
        return False, errors, warnings

    # 3) 检查死端 — 从每个状态出发最终都会进入环
    visited_all = set()
    for start_id in all_ids:
        if start_id in visited_all:
            continue
        path = []
        current = start_id
        while current is not None and current in all_ids and current not in path and current not in visited_all:
            path.append(current)
            current = transitions.get(current)
        if current is None or current not in all_ids:
            errors.append(f"从状态 {states[start_id]} 出发存在断裂路径")
            break
        if current in path:
            cycle_idx = path.index(current)
            for s in path[cycle_idx:]:
                visited_all.add(s)
            for s in path[:cycle_idx]:
                visited_all.add(s)
        elif current in visited_all:
            for s in path:
                visited_all.add(s)

    if errors:
        return False, errors, warnings

    # 4) 检查是否包含所有可能的状态（提示，非错误）
    if len(all_ids) < expected_states:
        warnings.append(f"图中包含 {len(all_ids)}/{expected_states} 个状态，"
                        f"缺少 {expected_states - len(all_ids)} 个状态")

    # 5) 检查是否形成完整闭环（所有状态在同一个环中）
    visited_all = set()
    cycle_count = 0
    for start_id in all_ids:
        if start_id in visited_all:
            continue
        path = []
        current = start_id
        while current in all_ids and current not in path and current not in visited_all:
            path.append(current)
            current = transitions.get(current)
        if current in path:
            cycle_idx = path.index(current)
            for s in path[cycle_idx:]:
                visited_all.add(s)
            cycle_count += 1
        elif current in visited_all:
            for s in path:
                visited_all.add(s)

    if cycle_count > 1:
        warnings.append("存在多个独立的闭环，并非所有状态互通")
    if len(visited_all) < len(all_ids):
        warnings.append("部分状态无法从起始状态到达")

    return True, [], warnings


def analyze(variables: list, states: dict, transitions: dict) -> dict:
    """
    分析状态转换图，生成驱动方程。

    参数
    ----
    variables : list[str]
        变量名列表（显示顺序，MSB → LSB），如 ['Q3','Q2','Q1','Q0']
    states : {id: binary_value_str}
        如 {'s0': '0000', 's1': '0001', 's2': '0010'}
    transitions : {from_id: to_id}
        每个状态到下一个状态的映射

    返回
    ----
    dict:
        success, errors(if any), start_state, variables, driving_equations
        (driving_equations 为方括号格式，需由调用方转为简写格式)
    """
    n_vars = len(variables)

    # ---- 校验 ----
    valid, errors, warnings = validate(states, transitions)
    if not valid:
        return {'success': False, 'errors': errors, 'warnings': warnings}

    # ---- 寻找起始状态 (优先 0000) ----
    zero_str = '0' * n_vars
    start_id = None
    for sid, val in states.items():
        if val == zero_str:
            start_id = sid
            break
    if start_id is None:
        start_id = next(iter(states.keys()))

    # ---- 遍历从起始状态出发的路径 ----
    ordered_states = []
    visited_order = set()
    current = start_id
    while current is not None and current not in visited_order:
        visited_order.add(current)
        ordered_states.append(current)
        current = transitions.get(current)

    # ---- 反转变量列表 (LSB first, 符合 simplifier 的位编码) ----
    rev_vars = list(reversed(variables))

    # ---- 对每个次态位收集最小项并化简 ----
    driving_equations = {}
    # 变量显示顺序: [Q3, Q2, Q1, Q0] (MSB → LSB)
    # 字符串索引:   0    1    2    3
    # bit_pos (0=LSB=Q0) → str_idx = n_vars - 1 - bit_pos

    for bit_pos in range(n_vars):
        str_idx = n_vars - 1 - bit_pos
        var_name = variables[str_idx]

        minterms = set()
        for sid in ordered_states:
            val = states[sid]
            next_id = transitions.get(sid)
            if next_id is None or next_id not in states:
                continue
            next_val = states[next_id]

            current_idx = _int_from_bit_str(val)
            if str_idx < len(next_val) and next_val[str_idx] == '1':
                minterms.add(current_idx)

        all_minterms = set(range(1 << n_vars))

        if not minterms:
            driving_equations[var_name] = "0"
        elif minterms == all_minterms:
            driving_equations[var_name] = "1"
        else:
            pis = _find_prime_implicants(minterms, n_vars)
            minimal = _minimal_cover(pis, minterms)
            simplified = _sop_to_expr(minimal, rev_vars)
            driving_equations[var_name] = simplified

    return {
        'success': True,
        'errors': [],
        'warnings': warnings,
        'start_state': states[start_id],
        'start_state_id': start_id,
        'variables': variables,
        'driving_equations': driving_equations,
        'ordered_states': [states[sid] for sid in ordered_states],
    }

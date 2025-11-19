import copy

# 집합 A 정의 (원소는 1부터 5까지)
SET_A = [1, 2, 3, 4, 5]
N = len(SET_A)

# --- 1. 관계 행렬 입력 기능 ---

def get_matrix():
    """사용자로부터 5x5 관계 행렬을 입력받는 함수"""
    print("\n--- 1. 관계 행렬 입력 ---")
    print(f"집합 A = {SET_A} 에 대한 5x5 관계 행렬을 입력합니다. (각 행의 원소 5개를 공백으로 구분하여 입력해주세요. 0 또는 1만 허용됩니다.)")
    
    R = []
    for i in range(N):
        while True:
            try:
                # 입력된 문자열을 공백 기준으로 분리하고 정수로 변환하여 리스트로 저장
                row_input = input(f"제 {i+1} 행 입력 (예: 1 0 0 1 0): ").strip()
                row = list(map(int, row_input.split()))
                
                # 입력된 원소의 개수와 값이 유효한지 검증
                if len(row) != N:
                    print(f"[오류] {N}개의 원소를 입력해야 합니다. 다시 시도해주세요.")
                    continue
                if not all(x in [0, 1] for x in row):
                    print("[오류] 원소는 0 또는 1만 허용됩니다. 다시 시도해주세요.")
                    continue
                
                R.append(row)
                break
            except ValueError:
                print("[오류] 잘못된 형식의 입력입니다. 정수를 공백으로 구분하여 입력해주세요.")
            except EOFError:
                # 안전 장치 (실행 환경에 따라 EOF가 발생할 수 있음)
                print("\n입력 오류 발생. 프로그램을 종료합니다.")
                return None
    
    print("\n[입력된 관계 행렬 R]:")
    print_matrix(R)
    return R

def print_matrix(R):
    """행렬을 보기 좋게 출력하는 함수"""
    if not R:
        return
    max_len = max(len(str(x)) for row in R for x in row) + 1
    
    # 행렬의 인덱스 출력 (편의를 위해 1부터 N까지)
    print("      " + "".join(f"{i:>{max_len}}" for i in SET_A))
    print("      " + "-" * (N * max_len))
    
    for i, row in enumerate(R):
        row_str = "".join(f"{x:>{max_len}}" for x in row)
        print(f"[{SET_A[i]}] | {row_str}")

# --- 2. 동치 관계 판별 기능 ---

def is_reflexive(R):
    """반사 관계(Reflexive)를 판별하는 함수"""
    # 주 대각선 원소 R[i][i]가 모두 1인지 확인 (i=0부터 N-1까지)
    for i in range(N):
        if R[i][i] == 0:
            return False
    return True

def is_symmetric(R):
    """대칭 관계(Symmetric)를 판별하는 함수"""
    # R[i][j]와 R[j][i]가 항상 같은지 확인 (i != j)
    for i in range(N):
        for j in range(i + 1, N): # i < j 인 경우만 확인하면 대칭 여부 판단 가능
            if R[i][j] != R[j][i]:
                return False
    return True

def boolean_matrix_multiply(R1, R2):
    """부울 행렬 곱셈 (A * B)을 수행하는 함수 (논리곱 ∧, 논리합 ∨)"""
    R3 = [[0] * N for _ in range(N)]
    for i in range(N):
        for j in range(N):
            # R3[i][j] = OR (R1[i][k] AND R2[k][j]) for k=0 to N-1
            sum_val = 0
            for k in range(N):
                sum_val = sum_val or (R1[i][k] and R2[k][j])
            R3[i][j] = sum_val
    return R3

def is_transitive(R):
    """추이 관계(Transitive)를 판별하는 함수 (R^2 ⊆ R)"""
    R_squared = boolean_matrix_multiply(R, R)
    
    # R^2 ⊆ R: R^2[i][j]가 1이면 R[i][j]도 1이어야 함
    for i in range(N):
        for j in range(N):
            if R_squared[i][j] == 1 and R[i][j] == 0:
                return False
    return True

def check_relation_properties(R):
    """관계의 성질을 판별하고 결과를 출력하는 함수"""
    print("\n--- 2. 동치 관계 판별 결과 ---")
    
    is_refl = is_reflexive(R)
    is_symm = is_symmetric(R)
    is_tran = is_transitive(R)
    
    print(f"[반사 관계]: {'O (만족)' if is_refl else 'X (불만족)'}")
    print(f"[대칭 관계]: {'O (만족)' if is_symm else 'X (불만족)'}")
    print(f"[추이 관계]: {'O (만족)' if is_tran else 'X (불만족)'}")
    
    is_equiv = is_refl and is_symm and is_tran
    
    if is_equiv:
        print("\n=> **입력된 관계는 동치 관계(Equivalence Relation)입니다.**")
    else:
        print("\n=> **입력된 관계는 동치 관계가 아닙니다.**")
        
    return is_equiv, is_refl, is_symm, is_tran

# --- 3. 동치 관계일 경우 동치류 출력 기능 ---

def find_equivalence_classes(R):
    """동치류([a]R)를 판별하고 출력하는 함수"""
    print("\n--- 3. 동치류 출력 ---")
    
    # 동치류: [a]R = {x in A | (a, x) in R}
    equivalence_classes = {}
    
    # 이미 확인된 원소를 추적하여 중복 계산 방지
    processed_elements = set()
    
    for i in range(N):
        element = SET_A[i]
        
        # 이미 다른 동치류에 포함된 원소는 건너뜀
        if element in processed_elements:
            continue
            
        current_class = set()
        for j in range(N):
            # R[i][j]가 1이면, i번째 원소(element)와 j번째 원소(SET_A[j])는 관계 R을 만족함
            if R[i][j] == 1:
                current_class.add(SET_A[j])
        
        # 동치류는 집합으로 관리
        current_class = frozenset(sorted(list(current_class)))
        equivalence_classes[element] = current_class
        processed_elements.update(current_class)
        
    # 모든 원소의 동치류를 출력 (동일한 동치류는 한 번만 출력되도록 처리)
    unique_classes = sorted(list(set(equivalence_classes.values())))
    
    print("\n[전체 동치류 (Partition of A)]:")
    for idx, eq_class in enumerate(unique_classes):
        # 동치류는 해당 동치류의 최소 원소로 대표하여 표시
        representative = min(eq_class)
        print(f"[{representative}]_R = {set(eq_class)}")

# --- 4. 폐포 구현 기능 ---

def reflexive_closure(R):
    """반사 폐포(Reflexive Closure) R^r = R ∪ I 를 구하는 함수"""
    R_r = copy.deepcopy(R)
    # 주 대각선 R[i][i]를 모두 1로 만듦
    for i in range(N):
        R_r[i][i] = 1
    return R_r

def symmetric_closure(R):
    """대칭 폐포(Symmetric Closure) R^s = R ∪ R^T 를 구하는 함수"""
    R_s = copy.deepcopy(R)
    # R[i][j] = 1 이면 R[j][i]도 1로 만듦
    for i in range(N):
        for j in range(i + 1, N):
            if R[i][j] == 1:
                R_s[j][i] = 1
            elif R[j][i] == 1:
                R_s[i][j] = 1
    return R_s

def transitive_closure(R):
    """추이 폐포(Transitive Closure) R^* 를 구하는 함수 (Warshall's Algorithm)"""
    R_star = copy.deepcopy(R)
    
    # Warshall의 알고리즘
    for k in range(N):
        for i in range(N):
            for j in range(N):
                # R*[i][j] = R*[i][j] OR (R*[i][k] AND R*[k][j])
                if R_star[i][j] == 0:
                    R_star[i][j] = R_star[i][k] and R_star[k][j]
    return R_star

def check_and_print_closure(original_R, closure_type, closure_func, is_satisfied):
    """폐포를 생성하고 결과를 출력하며 동치 관계 재판별을 수행하는 함수"""
    if is_satisfied:
        print(f"\n[SKIP] 이미 {closure_type} 관계를 만족하므로 폐포를 계산하지 않습니다.")
        return

    print(f"\n--- 4. {closure_type} 폐포 계산 및 재판별 ---")
    
    # 1. 폐포 계산
    R_closure = closure_func(original_R)
    
    # 2. 변환 전/후 출력
    print(f"[{closure_type} 폐포 변환 전 (R)]: ")
    print_matrix(original_R)
    
    print(f"\n[{closure_type} 폐포 변환 후 (R^{closure_type[0].lower()})]: ")
    print_matrix(R_closure)
    
    # 3. 폐포 변환 후 동치 관계 재판별 및 동치류 출력
    print(f"\n[R^{closure_type[0].lower()}에 대한 관계 성질 재판별]")
    is_equiv, _, _, _ = check_relation_properties(R_closure)
    
    if is_equiv:
        print("\n=> **폐포 변환 후, 이 관계는 동치 관계가 되었습니다.**")
        find_equivalence_classes_for_closure(R_closure)
    else:
        print("\n=> **폐포 변환 후에도 이 관계는 동치 관계가 아닙니다.**")

def find_equivalence_classes_for_closure(R):
    """폐포에 대한 동치류를 출력하는 함수 (출력 형식만 다름)"""
    # 이 함수는 find_equivalence_classes와 동일한 로직을 사용하지만, 
    # 출력 문구를 폐포에 맞게 조정합니다.
    
    equivalence_classes = {}
    processed_elements = set()
    
    for i in range(N):
        element = SET_A[i]
        if element in processed_elements:
            continue
            
        current_class = set()
        for j in range(N):
            if R[i][j] == 1:
                current_class.add(SET_A[j])
        
        current_class = frozenset(sorted(list(current_class)))
        equivalence_classes[element] = current_class
        processed_elements.update(current_class)
        
    unique_classes = sorted(list(set(equivalence_classes.values())))
    
    print("\n[변환된 관계에 대한 동치류 (Partition of A)]:")
    for idx, eq_class in enumerate(unique_classes):
        representative = min(eq_class)
        print(f"[{representative}]_R = {set(eq_class)}")


def main():
    """메인 실행 함수"""
    
    # 1. 관계 행렬 입력
    R = get_matrix()
    if R is None:
        return

    # 2. 동치 관계 판별
    is_equiv, is_refl, is_symm, is_tran = check_relation_properties(R)
    
    # 3. 동치 관계일 경우 동치류 출력
    if is_equiv:
        find_equivalence_classes(R)
    
    # 4. 폐포 구현 및 재판별
    # 반사 폐포
    check_and_print_closure(R, "반사", reflexive_closure, is_refl)
    
    # 대칭 폐포
    check_and_print_closure(R, "대칭", symmetric_closure, is_symm)
    
    # 추이 폐포
    check_and_print_closure(R, "추이", transitive_closure, is_tran)

if __name__ == "__main__":
    main()
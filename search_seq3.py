def greedy(start, cap=200000):
    A = list(start)
    reach = [False] * cap
    reach[0] = True
    for a in A:
        for s in range(cap - 1, a - 1, -1):
            if reach[s - a]:
                reach[s] = True
    m = max(A)
    while True:
        k = m + 1
        while k < cap and reach[k]:
            k += 1
        if k >= cap:
            return A, "cap"
        A.append(k)
        for s in range(cap - 1, k - 1, -1):
            if reach[s - k]:
                reach[s] = True
        m = k
        if len(A) > 5000:
            return A, "len"

for start in ([3,4,5,6], [2,3,4], [2,3,4,8,9], [2,3], [3,4,5,6,8]):
    A, why = greedy(start)
    s = sum(1/a for a in A)
    print(f"start={start}: len={len(A)} last={A[-1]} sum={s:.6f} ({why})")
    if start == [3,4,5,6]:
        print("  seq:", A[:50])

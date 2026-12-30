"""Section 12: exact lower bounds for the Harary graph H_{7,18} in R^4."""
from itertools import combinations

P = 101
V = range(18)
E = [(i, j) for i, j in combinations(V, 2) if min(j - i, 18 - j + i) in (1, 2, 3, 9)]
X = [[pow(4 * i + j, 5, P) for j in range(1, 5)] for i in V]


def rank(edges):
    """Row reduction of the squared-length Jacobian divided by two."""
    basis = {}
    for i, j in edges:
        row = [0] * 72
        for t in range(4):
            row[4 * i + t] = X[i][t] - X[j][t]
            row[4 * j + t] = -row[4 * i + t]
        for h in range(72):
            c = row[h] % P
            if not c:
                continue
            if h not in basis:
                inv = pow(c, -1, P)
                basis[h] = [u * inv % P for u in row]
                break
            row = [(u - c * v) % P for u, v in zip(row, basis[h])]
    return len(basis)


def main():
    # Checking all four-vertex deletions suffices for 5-connectivity.
    neighbors = [{j for j in V if (i, j) in E or (j, i) in E} for i in V]
    if len(E) != 63 or any(len(s) != 7 for s in neighbors):
        raise ValueError("Unexpected graph")
    for deleted in combinations(V, 4):
        remaining = set(V).difference(deleted)
        stack = [remaining.pop()]
        while stack:
            new = remaining & neighbors[stack.pop()]
            stack.extend(new)
            remaining -= new
        if remaining:
            raise ValueError(deleted)
    for edge in E:
        if rank([e for e in E if e != edge]) != 62:
            raise ValueError(edge)
    for v in V:
        edges = [e for e in E if v not in e]
        if len(edges) != 56 or rank(edges) != 56:
            raise ValueError(v)
    print("H(7,18): 5-connected; 63 edge deletions of rank 62; 18 vertex deletions of rank 56.")


if __name__ == "__main__":
    main()

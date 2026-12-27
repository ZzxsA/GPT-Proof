def step(n):
    return (3*n+53)//2 if n%2 else n//2
C = set()
z = 103
for i in range(29):
    C.add(z)
    z = step(z)
assert z == min(C) == 103 and len(C) == 29
assert sum(n%2 for n in C) == 17
for n in range(1,257):
    if n%53:
        for i in range(68):
            n = step(n)
        assert n in C
assert (3*256+53)**17 < 2**29 * 256**17
print("Rational grid check passed. Cycle length 29, odd count 17, minimum 103.")

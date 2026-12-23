"""Compare direct Rule 110 light cones and the eight-class map."""
def J(x,m):
    return (x>>1)+((2<=x%8<=6)<<(m-1))

if __name__=='__main__':
    tests=0
    for u in range(7):
        m=2*u+3
        for x in range(1<<(2*u+1)):
            row=[(x>>i)&1 for i in range(2*u+1)]
            y=x
            for k in range(u):
                row=[(110>>(4*l+2*c+r))&1 for l,c,r in zip(row,row[1:],row[2:])]
                for j in range(m):
                    y=J(y,m)
                assert all((y>>i)&1==bit for i,bit in enumerate(row))
            assert y%2==row[0]
            tests+=1
    print('All binary light cones, t=0..6:',tests,'matched.')

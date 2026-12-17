from hermlib import discriminant_form, print_form

def pi_power(i):
    # (1+i)^i as (real, imag) integers
    z = complex(1,1)
    re, im = 1, 0
    for _ in range(i):
        re, im = re - im, re + im
    return re, im

def Hmat(i):
    a,b = pi_power(i)
    # H = [[0, a+bi],[a-bi,0]]
    A = [[0, a],[a, 0]]
    B = [[0, b],[-b, 0]]
    return A,B

def Amat(i):
    k = (i+1)//2  # floor((i+1)/2)=ceil(i/2)
    a,b = pi_power(i)
    # A(i,k) = [[2^k, pi^i],[pi^i bar, -2^{i-k+1}]]
    A = [[2**k, a],[a, -2**(i-k+1)]]
    B = [[0, b],[-b, 0]]
    return A,B

if __name__ == "__main__":
    for i in range(0,7):
        A,B = Hmat(i)
        res = discriminant_form(A,B)
        print_form(f"H({i})  [[0,pi^{i}],[pibar^{i},0]]", res)
    for i in range(0,7):
        A,B = Amat(i)
        res = discriminant_form(A,B)
        print_form(f"A({i},{(i+1)//2})", res)

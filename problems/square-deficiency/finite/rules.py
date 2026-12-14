"""Fixed rules for finding the finite witnesses. No saved packing is read."""
from math import isqrt

UNIT = 10_000
END = 2**92

# rho, offset, A, alpha, B, beta, F, phi, G, omega (in 1/10000).
# The last profile keeps a prescribed intercept and unbiased rounding.
PROFILES = (
    (6172, 2733, 1055, 15033, 1888, 17133, 2074, 10102, 1377, 14370),
    (6138, 3401, 997, 13617, 2035, 14582, 2024, 9947, 1027, 11982),
    (6199, 2469, 1185, 12942, 1873, 16065, 2052, 10221, 2253, 15046),
    (6084, 2871, 990, 15578, 2006, 14517, 2116, 9669, 2663, 15224),
    (6113, -298, 1182, 13589, 2014, 16398, 2062, 9433, 2730, 12319),
    (6088, 1942, 1112, 14921, 2035, 16211, 1985, 10313, 2006, 14885),
    (6084, 2086, 1384, 15630, 2006, 15109, 2008, 10687, 1491, 23789),
    (6166, 1093, 1196, 12876, 1823, 17396, 1992, 9914, 2909, 12006),
    (6223, 2806, 2418, 14314, 1840, 15645, 1986, 10276, 3081, 15476),
    (6168, 1642, 3368, 15354, 1732, 15689, 1966, 11827, 2796, 10912),
    (6160, 924, 3310, 15584, 1900, 14456, 2204, 10948, 2792, 12075),
    (6152, 1239, 3179, 15389, 3177, 14578, 2085, 9005, 3168, 15390),
    (6164, 5237, 3008, 16398, 3254, 15083, 2094, 11042, 2958, 12274),
    (6323, 1792, 3034, 15552, 3052, 15367, 2163, 9447, 2424, 14213),
    (6260, 0, 3800, 17700, 3800, 17700, 2970, 7400, 7200, 15100),
)


def fifth(k):
    a, b = 0, 1 << ((k.bit_length()+4)//5)
    while a+1 < b:
        c = (a+b)//2
        if c**5 <= k:
            a = c
        else:
            b = c
    return a


def recipe(k, i):
    """h,b and nine coefficients v,A,alpha,B,beta,F,phi,G,omega."""
    if i == -2:
        return (0, isqrt(2*k)) + (0,)*9
    if i == -1:
        r = fifth(3*k//5)
        r += int(5*(2*r+1)**5 <= 96*k)
        return (0, r**3+3*r, UNIT*r) + (0,)*8
    rho, off, A, alpha, B, beta, gap, phi, cap, omega = PROFILES[i]
    u = UNIT
    v = isqrt(isqrt(rho**8*k//u**4))
    y = isqrt(v*u)
    h = y//u
    b = isqrt(k*(y+off)**2//(2*u*u))
    d = v**3 + 3*v*u**2
    z = isqrt((d-b*u**3)*u**2//d)

    def length(a):
        return (a*y**3+(u*h)**3//2)//(u*h)**3

    def angle(a):
        return (a*h*u+y//2)//y

    g = (cap*y*y+(u*h)**2//2)//(u*h)**2
    return (h, b, v, length(A), angle(alpha), length(B*(u+6*z)//(7*u)),
            angle(beta*z//u), length(gap), angle(phi), g, angle(omega))


def candidates(a):
    if a <= 15:
        return [-2]
    if a <= 33:
        return [-1]
    return {
        34: [0,1,3,2,4,5,7],
        35: [3,4,2,1,6,7,5,8,0,10],
        36: [5,7,3,4,6,8,1,9,2,10,11,12,0],
        37: [10,11,9,8,12,7,6,5,13,4,3,0],
        38: [12,11,10,13,9,8],
        39: [12,13,11,10],
        40: [13,12,11],
        41: [13,12,11],
        42: [13,12,11,14],
        43: [13,14],
        44: [14,13],
    }.get(a, [14])


def bits(a):
    for end, q in [(15,5), (27,4), (30,5), (32,6), (33,8), (37,9),
                   (38,8), (41,7), (46,6)]:
        if a <= end:
            return q
    return 5


def cells(a):
    step = 1 << (a-bits(a))
    for k in range((1 << (a-1))+step, (1 << a)+1, step):
        yield k-step+1, k

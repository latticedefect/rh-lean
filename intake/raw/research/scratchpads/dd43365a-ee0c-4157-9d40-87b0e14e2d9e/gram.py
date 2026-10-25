from math import sqrt
def lhs(q,Z,L,d):
    X=Z**(17/48)/L; Y=Z**(5747/12000)/L
    r=Y**2/(q*X*Y)
    inner=(q*X*Y/Y)*(1+r**(1/6)+r**2/Y)*Y**d
    return sqrt(inner)
def rhs(q,Z,L,d):
    return sqrt(3*q/L)*Z**(-3/16+(5747/24000)*d)
for Z in [2,16,1e3,1e6]:
    q=1;L=1;d=0
    print(Z,'hql',q<=Z**(499/4000),'hLl',L<=Z**(11/48),'lhs',lhs(q,Z,L,d),'rhs',rhs(q,Z,L,d))
# also the OpenAI version at 8999/48000
def rhs_o(q,Z,L,d):
    return sqrt(3*q/L)*Z**(8999/48000+(5747/24000)*d)
for Z in [2,16,1e3,1e6]:
    print('openai',Z,lhs(1,Z,1,0)<=rhs_o(1,Z,1,0))
# source_gram_power: exponent mismatch
print('descA exps',17/48+499/24000, 1501/12000, 'descB', -2999/24000, 'half',-3/8)

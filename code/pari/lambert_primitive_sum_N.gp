\\ Weight-1 (L_zeta) case, reduced to d(n).  f_m = sum_{ord zeta=m} L_zeta = sum_{d|m} mu(m/d) d G(q^d), G=sum d(n) q^n.
\\ CLAIM: f_m(t) = N_m(t) + t^(-1) H_m(e(-1/(m t))),  N_m(t)=sum_{d|m} mu(m/d) d Nexp(d t),  H_m(Y)=sum_{d|m} mu(m/d) G(Y^(m/d))
\p 40
default(parisizemax,2000000000);
G(q)=my(M=ceil(100/(-log(abs(q))))+5);sum(k=1,M,q^k/(1-q^k));
Gx(x)=if(abs(x)<0.12,1/4+(Euler-log(2*Pi*x))/(2*Pi*x)-sum(n=1,8,bernfrac(2*n)^2/(4*n^2*(2*n-1)!)*(2*Pi*x)^(2*n-1)),G(exp(-2*Pi*x)));
e(x)=exp(2*Pi*I*x);
Nexp(z)=my(r=sqrt(z));1/4+(log(2*Pi)+log(z)-I*Pi/2-Euler)/(2*Pi*I*z)+(2*I/Pi)*intnum(s=0,[oo,2*Pi*real(1/r)],Gx(s/r)*s/(1+z*s^2));
{foreach([2,3,4,5,6,12],m,foreach([I,0.6+0.4*I,1+I],t,my(q=e(t),M=ceil(100/(2*Pi*imag(t)))+5);
 my(f=sum(k=1,M,q^k/(1-q^k)*sum(s=1,m,if(gcd(s,m)==1,e(k*s/m)))));
 my(f2=sumdiv(m,d,moebius(m/d)*d*G(q^d)),Y=e(-1/(m*t)));
 my(rhs=sumdiv(m,d,moebius(m/d)*d*Nexp(d*t))+sumdiv(m,d,moebius(m/d)*G(Y^(m/d)))/t);
 printf("m=%d t=%s |f-divisor form|=%.1e |f-rhs|=%.1e\n",m,t,abs(f-f2),abs(f-rhs))));}
quit

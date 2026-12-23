\p 40
S(t)=my(M=ceil(60/imag(t))+5);sum(n=1,M,numdiv(n)*exp(2*Pi*I*n*t));
Gd(x)=my(M=ceil(60/real(x))+5);sum(n=1,M,numdiv(n)*exp(-2*Pi*n*x));
Ga(x)=1/4+(Euler-log(2*Pi*x))/(2*Pi*x)-sum(n=1,8,bernfrac(2*n)^2/(4*n^2*(2*n-1)!)*(2*Pi*x)^(2*n-1));
G(x)=if(abs(x)<0.12,Ga(x),Gd(x));
print("asymp check at 0.1: ",abs(Ga(0.1)-Gd(0.1)),"  at 0.05+0.05i: ",abs(Ga(0.05+0.05*I)-Gd(0.05+0.05*I)));
main(z)=1/4+(log(2*Pi)+log(z)-I*Pi/2-Euler)/(2*Pi*I*z);
Nglob(z)=my(r=sqrt(z));main(z)+(2*I/Pi)*intnum(s=0,[oo,2*Pi*real(1/r)],G(s/r)*s/(1+z*s^2));
g0(z)=(1/Pi)*intnum(t=[-oo,Pi/2],[oo,Pi/2], my(s=-1/2+I*t); zeta(s)*zeta(1-s)/sin(Pi*s)*exp(-s*log(z)));
Nmb(z)=main(z)+(I/2)*g0(z);
{foreach([0.6+0.4*I,1+I,-0.7+0.6*I,-2+0.3*I],z, L=S(z)-S(-1/z)/z; printf("H: z=%s |L-Nglob|=%.2e |L-Nmb|=%.2e\n",z,abs(L-Nglob(z)),abs(L-Nmb(z))));}
{foreach([0.5,1,3,0.3-0.8*I,-1-0.2*I,-3+0.01*I],z, printf("slit: z=%s |Nglob-Nmb|=%.2e\n",z,abs(Nglob(z)-Nmb(z))));}

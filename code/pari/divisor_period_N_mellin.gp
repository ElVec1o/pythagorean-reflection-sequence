\p 40
S(t)=my(M=ceil(70/imag(t))+5);sum(n=1,M,numdiv(n)*exp(2*Pi*I*n*t));
g0(z)=(1/Pi)*intnum(t=[-oo,Pi/2],[oo,Pi/2], my(s=-1/2+I*t); zeta(s)*zeta(1-s)/sin(Pi*s)*exp(-s*log(z)));
{foreach([0.3+0.4*I,1+I,2+0.5*I,-0.7+0.6*I],z, L=S(z)-S(-1/z)/z; R=L-1/4-(log(-2*Pi*I*z)-Euler)/(2*Pi*I*z);
 print(z,"  ratio=",R/g0(z)));}

\\ Weight-2 (product) case. zeta=e(s/m), c(k)=zeta^k-zeta^(-k) (odd), A=-1/(4 Pi^2).
\\ g(t)=sum_{k,l>=1} c(k) l e(k l t);  chat(l)=sum_{r mod m} c(r) e(r l/m)
\\ H(Y)=(1/m^2) sum_{n,l>=1} l chat(l) Y^(n l);  h|0 = t^(-2) H(e(-1/(m t)))
\\ CLAIM  N(t) = A*( D/t^2 + 2 S(t) ),  D=sum c(k)/k^2,  S(t)=sum_{n>=1} sum_{k>=1} c(k)/(k t+n)^2
\\        g - h|0 = N(t),   g + h|0 = N(-t)   on Im t>0.
\p 60
default(parisizemax,2000000000);
e(x)=exp(2*Pi*I*x);
A=-1/(4*Pi^2);
c(k,s,m)=e(k*s/m)-e(-k*s/m);
chat(l,s,m)=sum(r=0,m-1,c(r,s,m)*e(r*l/m));
g(t,s,m)=my(M=ceil(150/(2*Pi*imag(t)))+5);sum(k=1,M,my(q=e(k*t));c(k,s,m)*q/(1-q)^2);
H(Y,s,m)=my(M=ceil(150/(-log(abs(Y))))+5,ch=vector(m,l,chat(l,s,m)));sum(l=1,M,l*ch[(l-1)%m+1]*Y^l/(1-Y^l))/m^2;
Dp(p,s,m,J=0)=m^(-p)*sum(r=1,m,c(r,s,m)*zetahurwitz(p,J+r/m)); \\ sum_{k>mJ} c(k) k^-p, p>=2
D1(s,m,J)=-sum(r=1,m,c(r,s,m)*psi(J+r/m))/m;                    \\ p=1, conditionally convergent
\\ trigamma psi'(1+x) by shift + asymptotic series
tri(x)=my(K=60,y);x=x+1;y=x+K;sum(j=0,K-1,1/(x+j)^2)+1/y+1/(2*y^2)+sum(i=1,40,bernreal(2*i)/y^(2*i+1));
\\ S(t): k<=mJ directly, tail by the expansion psi'(1+x)=1/x-1/(2x^2)+sum B_2i/x^(2i+1)
S(t,s,m)=my(J=ceil(45/(m*abs(imag(t))+if(real(t)>0,m*real(t),0)))+1);sum(k=1,m*J,c(k,s,m)*tri(k*t))+D1(s,m,J)/t-Dp(2,s,m,J)/(2*t^2)+sum(i=1,40,bernreal(2*i)*Dp(2*i+1,s,m,J)/t^(2*i+1));
N(t,s,m)=A*(Dp(2,s,m)/t^2+2*S(t,s,m));
{foreach([[1,3],[1,4],[1,5],[2,5],[1,6],[2,7],[5,12]],v,my(s=v[1],m=v[2]);
 foreach([I,0.6+0.4*I,-0.7+0.6*I,1.3+0.3*I],t,my(G=g(t,s,m),h=H(e(-1/(m*t)),s,m)/t^2);
  printf("zeta=e(%d/%d) t=%s  |g-h-N(t)|=%.1e  |g+h-N(-t)|=%.1e  sizes g %.1e h %.1e N %.1e\n",s,m,t,abs(G-h-N(t,s,m)),abs(G+h-N(-t,s,m)),abs(G),abs(h),abs(N(t,s,m)))));}
\\ the ABSOLUTELY convergent Abel form used in Lean: T(k,n)=C(k)[1/(kt+n)^2-1/((k+1)t+n)^2], C(k)=sum_{j<=k}c(j)
{my(s=1,m=5,t=0.6+0.4*I,ex=S(t,s,m),C=vector(m,k,sum(j=1,k,c(j,s,m))));
 foreach([100,200,400,800],X,my(v=sum(k=1,X,C[(k-1)%m+1]*sum(n=1,X,1.*(1/(k*t+n)^2-1/((k+1)*t+n)^2))));printf("Abel double sum, box %d: error %.2e  (error*X=%.3f)\n",X,abs(v-ex),abs(v-ex)*X));}
\\ control: even c with mean zero must FAIL
c(k,s,m)=e(k*s/m)+e(-k*s/m);
{my(s=1,m=5,t=0.6+0.4*I);my(G=g(t,s,m),h=H(e(-1/(m*t)),s,m)/t^2);printf("control even c: |g-h-N|=%.1e |g+h-N(-t)|=%.1e (expected NOT small)\n",abs(G-h-N(t,s,m)),abs(G+h-N(-t,s,m)));}
quit

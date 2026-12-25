\\ Checks the printed R of the note (Prop. period) in cases (i) j=0 and (iii), and a zeta-free closed form for (i) j=0.
\p 38
default(parisizemax,2000000000);
e(x)=exp(2*Pi*I*x);
dH(p,v,m)=m^(-p)*sum(r=1,m,v[r]*zetahurwitz(p,r/m));
hat(v,m)=vector(m,n,sum(r=1,m,v[r]*e(r*n/m)));
GG(v,m,b,q)=my(M=ceil(95/(-log(abs(q))))+5);sum(k=1,M,my(Q=q^k);v[(k-1)%m+1]*if(b,Q/(1-Q)^2,Q/(1-Q)));
gs(v,m,b,q)=my(M=ceil(95/(-log(abs(q))))+5);sum(k=1,M,my(Q=q^k);v[(k-1)%m+1]*if(b,k,1)*Q/(1-Q));
\\ trapezoid rule on the vertical line (exponentially convergent; intnum on a long segment under-resolves)
J(v,m,b,ka,t)=my(vh=hat(v,m),h=1/30.);h/(2*Pi)*sum(j=-1800,1800,my(w=ka+1/2+I*j*h);gamma(w)*dH(w-b,vh,m)*zeta(w)*exp(w*log(m*t/2/Pi))/sin(Pi*w/2));
D0(v,m)=sum(r=1,m,v[r]*(1/2-r/m));
{foreach([[[1,-1/2,1/3,1/3,-1/2,1,2],7],[vector(5,k,2*cos(2*Pi*k/5)),5],[vector(3,k,2*cos(4*Pi*k/3)),3]],u,my(v=u[1],m=u[2]);
 \\ make v even: v[r]=v[m-r]
 for(r=1,m-1,v[m-r]=v[r]);
 my(rho=vecsum(v)/m,gc=-sum(r=1,m,v[r]*psi(r/m))/m-rho*log(m));
 foreach([I,0.6+0.4*I],t,my(T=-2*Pi*I*t,vh=hat(v,m),R=(gc-rho*(log(2*Pi)+log(t)-I*Pi/2))/T-D0(v,m)/2);
  my(L=GG(v,m,0,e(t))-GG(vh,m,0,e(-1/(m*t)))/(m*t));
  printf("(i) j=0 m=%d t=%s |g-h-(R+iJ/(m t))|=%.1e\n",m,t,abs(L-R-I*J(v,m,0,1,t)/(m*t)))));}
{foreach([[1,3],[1,5],[2,7]],u,my(m=u[2],v=vector(m,k,e(k*u[1]/m)-e(-k*u[1]/m)));
 foreach([I,0.6+0.4*I],t,my(T=-2*Pi*I*t,vh=hat(v,m),R=dH(2,v,m)/T^2-D0(v,m)/12);
  my(L=GG(v,m,1,e(t))-gs(vh,m,1,e(-1/(m*t)))/(m^2*t^2));
  printf("(iii) zeta=e(%d/%d) t=%s |g-h-(R+iJ/(m^2 t^2))|=%.1e\n",u[1],m,t,abs(L-R-I*J(v,m,1,2,t)/(m^2*t^2)))));}
\\ zeta-free closed form, (i) j=0 : N = R + (2i/Pi) int_0^oo G[chat](s/sqrt(m t)) s/(1+m t s^2) ds,  G[chat](x)=sum chat(k) e^{-2 Pi k l x}
\\ integrand is ~ alpha+beta*log(s) at s=0, so truncating at s=a costs O(a log a): a weak check only (the Mellin form above is the precise one)
{my(m=5,v=vector(5,k,2*cos(2*Pi*k/5)),vh=hat(v,m),gc=-sum(r=1,m,v[r]*psi(r/m))/m);
 my(Gh=(x->GG(vh,m,0,exp(-2*Pi*x))));
 foreach([I,0.6+0.4*I],t,my(T=-2*Pi*I*t,R=gc/T-D0(v,m)/2,z=m*t,r=sqrt(z));
  my(L=GG(v,m,0,e(t))-GG(vh,m,0,e(-1/(m*t)))/(m*t));
  my(K=a->(2*I/Pi)*(intnum(s=a,1,Gh(s/r)*s/(1+z*s^2))+intnum(s=1,25,Gh(s/r)*s/(1+z*s^2))));
  foreach([1/25,1/50,1/100],a,printf("closed form (i) m=5 t=%s a=%s: raw %.1e  Richardson %.1e\n",t,a,abs(L-R-K(a)),abs(L-R-2*K(a/2)+K(a)))));}
quit

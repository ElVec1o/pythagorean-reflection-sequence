\p 30
g(t)=my(M=ceil(40/imag(t)));sum(n=1,M,numdiv(n)*exp(2*Pi*I*n*t));
{foreach([0.5,0.7071067811865,1.3],x, foreach([0.04,0.02,0.01,0.005,0.0025],e,
  t=x+e*I; G=g(t); H=g(-1/t)/t;
  printf("x=%.3f eps=%.4f |g|=%.3e  |g-H|=%.4e  |g+H|=%.4e\n",x,e,abs(G),abs(G-H),abs(G+H))));}

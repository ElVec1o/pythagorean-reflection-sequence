# The growth series of the generic right-triangle reflection group is not D-finite

A 50-minute research talk, written from `paper/journal/paper2a.tex` alone. Labels in brackets are
the labels of that paper; "the companion" means the companion preprint cited there as
[Bonfioli2026bB].

## Timing

| # | Section | Minutes | Clock |
|---|---------|---------|-------|
| 1 | Motivating example | 5 | 0:00 to 0:05 |
| 2 | The idea | 5 | 0:05 to 0:10 |
| 3 | Outline and main theorem, with standing | 4 | 0:10 to 0:14 |
| 4 | The building blocks, the travel operator, the q-cosine | 6 | 0:14 to 0:20 |
| 5 | Board lemma: the travel determinant, proved in full | 12 | 0:20 to 0:32 |
| 6 | Infinitely many travel poles; the numerators do not vanish | 5 | 0:32 to 0:37 |
| 7 | From the travel resolvent to U and V | 6 | 0:37 to 0:43 |
| 8 | Beyond algebraicity | 2 | 0:43 to 0:45 |
| 9 | Standing and limits | 3 | 0:45 to 0:48 |
| 10 | Open questions | 2 | 0:48 to 0:50 |
| | Total | 50 | |

Board plan: three panels. Left panel holds definitions that stay up all talk ($W_{\rm univ}$,
$q=x^2$, $\mathcal T$, $F(\lambda,q)$). Middle panel is the proof of the board lemma. Right panel is
the standing table, written in section 3 and filled in during sections 7 and 9.

---

## 1. Motivating example (0:00 to 0:05)

**Board (left panel).**

- Right triangle $T$, side reflections $R_0,R_1,R_2$, group $W_T=\langle R_0,R_1,R_2\rangle\le\mathrm{Aff}(\R^2)$.
- Generic angle parameter: $W_T=W_{\rm univ}$.
- $U(x)=\sum_n u_nx^n$, growth series with respect to $\{R_0,R_1,R_2\}$.
- $u_n = 1,3,5,8,13,21,34,55,89,\dots$ (OEIS A396406).

**Say.**

- The first terms are Fibonacci numbers: $u_n=F_{n+3}$ for $1\le n\le 9$. At $n=10$ the sequence
  leaves the Fibonacci numbers. A naive reader would guess a rational growth series. The theorem
  says the series is not even D-finite.
- The growth rate is not the golden ratio either: it is $\beta_2=1.4916177871\ldots$, not
  $1.618\ldots$.
- The generating set is not chosen. It is the three side reflections, imposed by the geometry.
- Every right triangle group agrees with $W_{\rm univ}$ in a ball of finite, effectively computable
  radius and deviates beyond it (cited from the first paper of the series; for the $(1,2)$ triangle
  the first deviation is at depth 33). The theorem is about $W_{\rm univ}$, not about a specific
  triangle.
- Context, all prior work: hyperbolic groups have rational growth for every finite generating set
  (Cannon). Coxeter systems have rational growth (Steinberg's formula). Natural generating sets of
  wreath products give algebraic series (Parry). Stoll found a transcendental growth series for the
  higher Heisenberg group $H_5$, and the 3-dimensional Heisenberg group is rational for every
  generating set (Duchin and Shapiro). For polynomial and intermediate growth, Pólya-Carlson gives
  rational or natural boundary.
- $W_{\rm univ}$ is virtually the lamplighter $\Z\wr\Z$, so it is not finitely presented and
  not a Coxeter group. So neither Steinberg nor Parry applies, and the series has exponential
  growth with radius of convergence $1/\beta_2=0.6704\ldots<1$, so Pólya-Carlson does not apply
  either.

## 2. The idea (0:05 to 0:10)

**Board (left panel, under the definitions).**

> Find infinitely many poles of $U$ inside $|x|<1$, beyond the radius of convergence.

Three classical facts then finish:

1. An algebraic function has finitely many poles in the disc.
2. A pole of a solution of a linear ODE with coefficients holomorphic near $|x|\le1$ is a zero of
   the leading coefficient [lem:odeposes].
3. An integer power series meromorphic on a simply connected domain of conformal radius $>1$ is
   rational (Pólya-Bertrandias) [thm:PB].

**Say.**

- The proof never looks at coefficients. It continues $U$ meromorphically to the unit disc and
  locates poles there.
- The poles come from a single explicit operator, the travel operator, whose Fredholm determinant is
  a q-cosine. That is the one computation I will do in full.
- Two words of honesty up front: the paper is unrefereed, and the statements about $U$ itself rest
  on two theorems whose standing I will state precisely in section 3. The statements about the
  travel resolvent do not.

## 3. Outline and main theorem (0:10 to 0:14)

**Board (right panel).**

Main Theorem [paper, Main Theorem]:

- (i) $U$, $V$ continue to meromorphic functions on $|x|<1$ with infinitely many poles there,
  accumulating at $|x|=1$.
- (ii) Hence transcendental, not D-finite, $(u_n)$ not P-recursive; no linear $q$-difference
  equation with $Q$ not a root of unity; no Mahler equation; the case $Q=-1$ is also stated
  [cor:Qminusone]; $|x|=1$ is a natural boundary.
- (iii) The travel resolvent $G^T_0=\Sigma_0/(1-\Sigma_1)\in\Z[[q]]$ has all of these, in $q$.
- (iv) Growth rate $\beta_2=1.4916177871\ldots$, with $\beta_2^{-2}$ the smallest zero in $(0,1)$ of
  $q\mapsto J^{(3)}_{-1/2}(Z(q);q^2)$.

Standing table (start it now):

| Statement | Standing |
|---|---|
| (iii), travel resolvent | unconditional |
| (i), (ii) for $U$, $V$ | rest on Theorem (M) [thm:model], through [thm:realpoles]; no numerical input (the Mahler part also uses a verified window bound; $Q=-1$ also uses [thm:RJ] and certificates) |
| (iv) | Theorem (M), an exact-rational certificate for $q_1$, and a hand-proved positivity segment |

**Say.** $V$ is the relaxed companion: word length is realised by strand walks in a finite
transition system; allowing free isolated cycles gives a relaxed length $\ell_R$, with
$\ell_T=\ell_R+2c$, $c\ge0$ a cycle count. Outline: blocks and travel operator; the determinant
(board); the pole set; the transfer to $U$ and $V$; consequences; limits; open questions.

## 4. Building blocks, travel operator, q-cosine (0:14 to 0:20)

**Board (left panel).**

- $q=x^2=e^{-\tau}$.
- Four integer power series $\Sigma_0,\Sigma_1$ (travel), $S_0,S_1$ (bulk), from a $k$-recursion
  with Lambert-series factors.
- $\Sigma_1 = 2q+2q^3-4q^4+6q^5-\cdots$.
- Travel poles: $q_1<q_2<\cdots$, $\Sigma_1(q_m)=1$.
- $K=[q^{\max(s,s')}]_{s,s'\ge0}$, $D_e=\mathrm{diag}(2q^{1+s})$, $\mathcal T=D_eK$.
- $\mathbf S=D_e^{1/2}KD_e^{1/2}$.
- $F(\lambda,q)=\sum_{k\ge0}\dfrac{(-2\lambda(1-q))^k q^{k^2}}{(q;q)_{2k}}$.
- q-cosine (Koornwinder and Swarttouw): $\cos(z;q^2)=\sum_j(-1)^jq^{j^2+j}z^{2j}/(q;q)_{2j}$.

**Say.**

- [prop:qtrig]: collapsing the $k$-recursion on its odd ladders gives $1-\Sigma_1=\cos(Z;q^2)$
  with $Z=\sqrt{2(1-q)/q}$, and $1-S_1=S_e=\cos(z_0;q^2)$ with $z_0=\sqrt{2(1-q)}$. The per-term
  identity is machine-checked in Lean 4 (per the paper).
- With the Hahn-Exton normalisation, $\cos(x;q^2)=c_q x^{1/2}J^{(3)}_{-1/2}(x;q^2)$, $c_q>0$. So
  travel poles are zeros of a Hahn-Exton q-Bessel function [cor:qbessel].
- [prop:travelinv]: the denominator $1-\Sigma_1$ is the same, cycle-marker-free, in the series of
  $U$ and of $V$. Proof: the closed-form cycle count is $0$ on every pure-travel element (Lean,
  `TravelInvCTrue`), and the hand-proved assembly theorem (M3') keeps the marker $y$ out of the
  travel operator. An earlier proof through "no gap edge forces $c=0$" was incomplete; the
  statement is unchanged.
- The travel resolvent $G^T_0=\Sigma_0/(1-\Sigma_1)$ has integer coefficients
  $2,6,10,26,54,114,274,\dots$. These are not counts of pure-travel elements, which are
  $1,3,5,8,12,\dots$.
- Remark for the audience [rem:qstring]: up to transposition,
  $\mathcal T=\frac{2q}{1-q}K_q$, with $K_q$ the Jackson-integral operator with kernel $\min(x,t)$:
  the compliance operator of a q-string fixed at 0 and free at 1. As $q\to1$ one recovers the
  classical string with eigenvalues $4/((2k-1)^2\pi^2)$. This is the heuristic for everything in
  section 6.

## 5. Board lemma: the travel determinant (0:20 to 0:32)

**Statement (middle panel).** Let $0<q<1$. Then $\mathbf S$ is positive definite and trace class
on $\ell^2(\Z_{\ge0})$, $\mathrm{tr}\,\mathbf S=2q/(1-q^2)$, and for every $\lambda\in\C$

$$
\det(I-\lambda\mathbf S)=\sum_{k\ge0}(-\lambda)^k\sum_{|I|=k}\det\mathbf S[I,I]
=\sum_{k\ge0}\frac{(-2\lambda(1-q))^kq^{k^2}}{(q;q)_{2k}}=F(\lambda,q),
$$

and $F(\lambda,q)=\cos(\sqrt\lambda\,Z;q^2)$. In particular $1-\Sigma_1=F(1,q)=\det(I-\mathcal T)$.
This is [thm:fredholm] (i), (iii), (v).

**Proof, as written on the board.**

*Step 1: positivity and trace class (2 min).* For $x\in\ell^2$ put $X=D_e^{1/2}x\in\ell^1$
(Cauchy-Schwarz). Use $q^{\max(s,s')}=(1-q)\sum_{t\ge\max(s,s')}q^t$. Then

$$
\langle x,\mathbf Sx\rangle=\langle X,KX\rangle=(1-q)\sum_{t\ge0}q^t\Bigl|\sum_{s\le t}X_s\Bigr|^2\ge0,
$$

with equality only if all partial sums of $X$ vanish, so $X=0$, so $x=0$. $\mathbf S$ is
Hilbert-Schmidt, hence bounded; a positive operator with summable diagonal is trace class. Trace:
$\sum_s 2q^{1+s}q^s=2q/(1-q^2)$.

*Step 2: von Koch expansion (1 min).* For trace-class $A$,
$\det(I-\lambda A)=\sum_k(-\lambda)^k\,\mathrm{tr}\,\Lambda^k(A)$ (Simon, Trace Ideals, Ch. 3).
In the basis $e_{s_1}\wedge\cdots\wedge e_{s_k}$, $s_1<\cdots<s_k$, the diagonal entries of
$\Lambda^k(\mathbf S)$ are the principal minors. Minors of a positive operator are $\ge0$, so all
sums below converge absolutely.

*Step 3: one minor (3 min).* Fix $I=\{s_1<\cdots<s_k\}$ and $a_i=q^{s_i}$, a decreasing sequence.
$K[I,I]=(a_{\max(i,j)})_{i,j}$. Subtract row $i+1$ from row $i$ for $i<k$. In row $i$, entry $j$
becomes $a_{\max(i,j)}-a_{\max(i+1,j)}$, which is $a_i-a_{i+1}$ for $j\le i$ and $0$ for $j>i$. The
matrix is lower triangular with diagonal $a_1-a_2,\dots,a_{k-1}-a_k,a_k$. So

$$
\det K[I,I]=q^{s_k}\prod_{i<k}(q^{s_i}-q^{s_{i+1}}).
$$

With $D_e$ diagonal, $\det\mathbf S[I,I]=\det D_e[I,I]\det K[I,I]$. Write gaps
$g_i=s_{i+1}-s_i\ge1$. Then $q^{s_k}\prod_{i<k}q^{s_i}=q^{\sum s_i}$, and

$$
\det\mathbf S[I,I]=2^kq^k\,q^{2(s_1+\cdots+s_k)}\prod_{i<k}(1-q^{g_i}).
$$

*Step 4: sum over $I$ (4 min).* $s_1+\cdots+s_k=ks_1+\sum_{j<k}(k-j)g_j$. The sum over $s_1\ge0$
and $g_1,\dots,g_{k-1}\ge1$ factorises. One-line identity:

$$
\sum_{g\ge1}q^{2rg}(1-q^g)=\frac{q^{2r}}{1-q^{2r}}-\frac{q^{2r+1}}{1-q^{2r+1}}
=\frac{q^{2r}(1-q)}{(1-q^{2r})(1-q^{2r+1})}.
$$

With $r=k-j$ running over $1,\dots,k-1$ and $\sum_{s_1\ge0}q^{2ks_1}=1/(1-q^{2k})$:

$$
\sum_{|I|=k}\det\mathbf S[I,I]=\frac{(2q)^k}{1-q^{2k}}\prod_{r=1}^{k-1}\frac{q^{2r}(1-q)}{(1-q^{2r})(1-q^{2r+1})}.
$$

The denominators multiply to $(q;q)_{2k}/(1-q)$, and $q^k\cdot q^{2\sum_{r<k}r}=q^{k^2}$, so this is

$$
\frac{(2(1-q))^k\,q^{k^2}}{(q;q)_{2k}}.
$$

The case $k=1$ is the trace, $2q/(1-q^2)$: check on the board.

*Step 5: the q-cosine (1 min).* $Z^2=2(1-q)/q$, so $(2\lambda(1-q))^kq^{k^2}=q^{k^2+k}(\sqrt\lambda Z)^{2k}$,
and $F(\lambda,q)=\cos(\sqrt\lambda Z;q^2)$. At $\lambda=1$ this is $1-\Sigma_1$ by [prop:qtrig].

*Step 6: transfer to $\mathcal T$ (1 min).* $\mathcal T[I,I]=D_e[I,I]K[I,I]$ and
$\mathbf S[I,I]=D_e[I,I]^{1/2}K[I,I]D_e[I,I]^{1/2}$ have the same determinant, so the Fredholm series
formed with the minors of $\mathcal T$ is the same function. Eigenvectors correspond by
$R=D_e^{1/2}\phi$. (The two operators are not boundedly similar; only equality of minors and the
eigenvector correspondence are used.) $\square$

**Worked example, smallest non-trivial case ($k=2$), done by hand on the board.** $I=\{s_1,s_1+g\}$:
$\det\mathbf S[I,I]=4q^2q^{2(2s_1+g)}(1-q^g)$. Summing,
$\frac{4q^2}{1-q^4}\cdot\frac{q^2(1-q)}{(1-q^2)(1-q^3)}=\frac{4(1-q)^2q^4}{(q;q)_4}$, which is the
$k=2$ term of $F$. Expanding $F(1,q)$ to order $q^5$ reproduces $1-\Sigma_1=1-2q-2q^3+4q^4-6q^5+\cdots$.

**Say after the proof.** The paper reports a double-precision check of this identity against
truncated matrices at $q=0.3,0.6,0.8$ and four values of $\lambda$, to within $3.2\cdot10^{-15}$.
The proof does not depend on it.

## 6. Infinitely many travel poles; numerators (0:32 to 0:37)

**Board (middle panel, after erasing Steps 1 to 4).**

- $F(\lambda,q)=\prod_k(1-\lambda/\lambda_k(q))$, $0<\lambda_1<\lambda_2<\cdots$, all simple
  [thm:fredholm (iv)], from Koelink-Swarttouw: zeros of $J^{(3)}_\nu$, $\nu>-1$, are real, simple,
  infinitely many; here $\nu=-1/2$, base $q^2$.
- (a) $1/\lambda_1<\mathrm{tr}\,\mathbf S$, so $\lambda_1(q)>(1-q^2)/(2q)$; no travel pole in
  $(0,\sqrt2-1]$.
- (b) $\lambda_k(q)/(1-q)\to(2k-1)^2\pi^2/8$ as $q\to1^-$ (domination plus Hurwitz; the limit of
  $F(\varepsilon y,1-\varepsilon)$ is $\cos\sqrt{2y}$).
- (c) Each $\lambda_k$ is continuous and crosses $1$; distinct branches cross at distinct points by
  simplicity. Infinitely many travel poles [prop:infpolesalt].
- Local finiteness in $(0,1)$ [lem:polefinite], so they accumulate only at $q=1$.
- Pole invariant [lem:halfstep], [prop:numnonvanish]: at every travel pole
  $\Sigma_0(q_m)S_0(q_m)=2q_m/(1-q_m)\ne0$.

**Say.**

- No asymptotic estimate of a q-series is used for the infinitude. No single-crossing property is
  needed either.
- Worked sanity check: $q_1=\beta_2^{-2}\approx0.4494$, which is above $\sqrt2-1\approx0.4142$, as
  (a) requires.
- The numerators are q-sines at the same two arguments [lem:qsinenum]. The invariant is the
  q-Pythagorean identity $c(u)c(q^{1/2}u)+q^{3/2}\mathfrak s(u)\mathfrak s(q^{1/2}u)=1$, equivalent
  to the Hahn-Exton q-Wronskian, evaluated at $u=Z$ where $c(Z)=0$.
- Consequence, unconditional [thm:travelres]: $G^T_0$ has a pole at every $q_m$, so infinitely many
  poles in the disc, so it is transcendental. With the pole set from (c), no numerical input enters.

## 7. From the travel resolvent to U and V (0:37 to 0:43)

**Board (right panel).**

- Bivariate series $\mathcal W(x,y)=\sum w_{n,c}x^ny^c$, $V=\mathcal W(x,1)$, $U=\mathcal W(x,x^2)$
  (uses $\ell_T=\ell_R+2c$, formalised in Lean).
- Theorem (M) [thm:model]: $\mathcal W=\mathcal W_++\mathcal W_-+\mathcal W_0$,
  $\mathcal W_++\mathcal W_-=\frac1{2x}\langle\lambda^{(y)},(I-\mathcal T)^{-1}D_e\lambda^{(y)}\rangle$,
  $\mathcal W_0$ contains no travel resolvent.
- Bulk denominator cleared [lem:forward]: $\mathcal W(\cdot,y)=N_y/D_y^2$, $D_y=S_e-\mathfrak gP_{12}$.
- Local form [prop:shape]: leading coefficient of $N_y$ at $q_m$ is
  $\frac{c_\star}{2x_m}\widetilde\Pi_y(q_m)^2$, $\widetilde\Pi_y=\langle\widetilde\lambda^{(y)},R\rangle$,
  $R$ spanning $\ker(I-\mathcal T(q_m))$, normalised by $\sum_sq^sR_s=1$.
- Reduced pairing [prop:Pitilde]: $\widetilde\Pi_1(q_m)=\frac{x(1+x)}{1-q}(A-xB)$,
  $A=\cos(xZ;q^2)$, $B=\cos(Z/x;q^2)$; zero separation [lem:Ezeros] gives $AB<0$.

**Say.**

- Meromorphic continuation of the explicit operator expressions to $|x|<1$ is [lem:mero], by the
  analytic Fredholm theorem, with identification of Taylor series at $0$.
- Why a square: the top Laurent coefficient of $(I-\mathcal T)^{-1}$ is rank one,
  $c_\star\langle L,\cdot\rangle R$, with left null vector $L_s=R_s/e_s$, because $K$ is symmetric.
  Then $\langle L,D_e\lambda\rangle=\langle R,\lambda\rangle$, so the same pairing appears twice.
- The junction is not of rank one, so the numerator does not factor through a bulk sum. Two shift
  identities for $R$ collapse it anyway. Sketch, one minute each: with $X=\sum_b\Psi_b(KR)_b$,
  summing in the two orders and using $R_s=2q^{s+1}(KR)_s$ gives $X=q(1+2t_1)/(1-q)$; a second sum
  $Y$ gives $Y=1+qY$. The closed form is then the algebra $(1+x)q+q+x=x(1+x)^2$.
- Non-vanishing: $P_{12}=-\frac12(A+B)$ identically (ladder collapse plus a half-step rule), so
  $X$ and $Y$ give $\widetilde\Pi_y$ as $aA-bB$ with $a,b>0$. The points $xZ$, $Z/x$ sit half a
  $q$-step either side of the zero $Z$; a Casoratian monotonicity argument shows consecutive zeros
  of the $q$-cosine are more than a full $q$-step apart (zero theory of Koelink-Swarttouw; not new),
  so $A$ and $B$ have opposite signs.
- Conclusion [thm:realpoles], [thm:V], [thm:U]: $V$ and $U$ have a pole at every $x_m$, of order
  $\pi+2s_y\ge1$. Hence transcendental. No gate, no lower bound for $S_e$, no numerical input.
- Additional result [thm:RJ]: the closed form
  $(1-\mathfrak g_Vt_1)\,\Pi_1(q_m)=\frac{2q(1+x)}{1-q}\bigl(t_1+\frac{1+x}{2x}\bigr)$ and its
  positivity, from the gate for $\tau_m\le5\cdot10^{-3}$ and an MPFR certificate at the first
  twelve poles; used for the exact pole order and the poles at $-x_m$, not for the main theorem.
- Also: poles at $-x_m$ [prop:minusx], [prop:Vminusx]. For $V$ the two leading terms cancel and the
  sign is decided at order $\tau^2$: $0.073\tau^2\le\beta_m\le0.187\tau^2$, with derivative bounds
  from an interval-arithmetic evaluation.

## 8. Beyond algebraicity (0:43 to 0:45)

**Board (left panel, bottom).**

- Not D-finite [thm:nonDfinite], even with coefficients holomorphic near $|x|\le1$.
- $\mathcal W$ not D-finite in $(x,y)$ (Lipshitz substitution) [cor:Wnotdfinite].
- No $q$-difference equation, $Q$ not a root of unity; no Mahler equation [prop:noqdiff].
- Natural boundary $|x|=1$ via Pólya-Bertrandias [thm:natboundary].
- Accumulation of poles: proved at $q=-1$ and $q=\pm i$ for $G^T_0$ (saddle resummation, Rouché,
  landscape certificates); every point of $\arg q\in[0.286\pi,1.714\pi]$ for $G^T_0$ [thm:arc];
  $\arg x\in[\pi/6,5\pi/6]\cup[7\pi/6,11\pi/6]$ for $U,V$ [cor:arcUV].

**Say.** The natural boundary argument: if $f$ continued across an arc, add a small disc and its
conjugate; the domain has conformal radius $>1$ by Schwarz's lemma; Pólya-Bertrandias makes $f$
rational; contradiction. For the arcs the paper gives proof sketches; the full proofs are in notes
in the project repository, not in the paper.

## 9. Standing and limits (0:45 to 0:48)

**Board (right panel, completed).**

| Item | Standing as stated in the paper |
|---|---|
| Travel determinant, travel poles, numerators, transcendence and natural boundary of $G^T_0$ | Hand proofs in the paper; unconditional; no numerical input for transcendence |
| $q$-trigonometric collapses [prop:qtrig], [lem:qsinenum] | Exponent bookkeeping machine-checked in Lean 4 |
| Metric identity $\ell_T=\ell_R+2c$, faithfulness of the model | Formalised in Lean 4 |
| Block decomposition (M3') of Theorem (M) | Hand proof in the companion; two independent reviews; checked against exact enumeration to $x^{26}$; not formalised |
| Poles of $U$, $V$ at every $x_m$ [thm:realpoles] | Hand proof in the paper given (M); no numerical input |
| Closed form of the junction pairing (additional) | Hand proof in the paper; algebraic core in Lean 4 with eigen-relations, gate and analytic estimates as hypotheses |
| Positivity of the pairing, $\tau_m\le5\cdot10^{-3}$ (additional) | Analytic, given the gate |
| Gate, amplitude estimate, $S_e$ lower bound (additional) | In the companion, partly by verified interval arithmetic |
| Positivity at the first twelve poles (additional) | MPFR interval certificate |
| Mahler part of [prop:noqdiff] | Uses a window statement from the companion, which rests on a verified interval bound |
| Accumulation at $q=-1$, $q=\pm i$ | Proof in the paper plus interval-arithmetic landscape certificates |
| Arcs [thm:arc], [cor:arcUV], and $Q=-1$ for $U,V$ [cor:Qminusone] | Proof sketches in the paper; full proofs and Arb certificates in repository notes |

**Say, plainly.**

- The paper is unrefereed.
- The main theorem for $U$ and $V$ rests on Theorem (M) alone; the sign of the pairing, the poles
  at $-x_m$ and the accumulation off the real axis also use (R-J). The weakest link is (M3'): a long
  hand proof, reviewed, checked against enumeration to order 26, not formalised.
- The long proofs are in the companion, which I am not presenting today.
- Prior work used as black boxes: Koornwinder-Swarttouw (q-cosine, q-Pythagorean identity),
  Koelink-Swarttouw (zeros of Hahn-Exton functions), Swarttouw and Olde Daalhuis (q-Wronskian),
  Simon (Fredholm determinants), Pólya and Bertrandias, Lipshitz, Olver (Laplace's method with
  complex parameter), Stanley (D-finite iff P-recursive).
- Not claimed: anything about a particular triangle beyond its universality depth; any statement
  for other generating sets; the termwise inequality $u_n\le v_n$ (the paper says it is not proved
  and not used).

## 10. Open questions (0:48 to 0:50)

**Board.**

1. Are the poles of $U$ dense on $|x|=1$? Proved on two arcs, open off them (away from $x=\pm1$).
2. Can the hazard induction behind the arcs pass $\ell\approx0.484$ (the "golden threshold")?
3. Are $U$ and $V$ D-algebraic? The pole argument cannot decide it:
   $1/\cos(\pi/(1-x))$ has infinitely many poles accumulating at $x=1$ and is D-algebraic.
4. Is $\beta_2$ irrational or transcendental? Open.
5. Is $(u_n \bmod p)$ non-automatic for some prime $p$? This would give an analysis-free proof via
   Christol.
6. A uniform count of travel poles in a window, equivalently of zeros of $\cos(\cdot;q^2)$ in
   $(0,Z(q))$ as $q\to1$.

---

## Anticipated questions

**Q. Is this just Pólya-Carlson?**
No. Pólya-Carlson needs radius of convergence 1. Here the radius is $0.6704\ldots$. The argument
uses meromorphy on the larger disc $|x|<1$ and infinitely many poles inside it, then Pólya-Bertrandias
for the natural boundary.

**Q. Transcendence of growth series depends on the generating set. Why this one?**
It is the set of side reflections, fixed by the geometry. The paper claims nothing for other
generating sets. Stoll's $H_5$ example shows the dependence can be real.

**Q. What exactly is unconditional?**
Everything about the travel resolvent $\Sigma_0/(1-\Sigma_1)$: transcendence, non-D-finiteness,
natural boundary, $q$-difference and Mahler exclusions (the Mahler part via a verified bound from
the companion). The main statements about $U$ and $V$ rest on Theorem (M) alone; the poles at
$-x_m$ and the accumulation off the real axis also use (R-J).

**Q. Could the residue cancel between sectors, or against $\mathcal W_0$?**
After clearing $D_y^2$, $D_y^2\mathcal W_0$ is holomorphic on the whole disc and has no travel
resolvent. There are no cross terms between sectors. The leading coefficient is a non-zero
constant times $\widetilde\Pi_y^2$.

**Q. Do you need each eigenvalue branch to cross 1 only once?**
No. Each branch crosses at least once by continuity, and two branches cannot equal 1 at the same
$q$ because the eigenvalues are simple. That gives infinitely many distinct travel poles.

**Q. Why are the eigenvalues simple?**
They are reciprocals of squared zeros (rescaled) of $J^{(3)}_{-1/2}(\cdot;q^2)$, which are simple by
Koelink-Swarttouw for $\nu>-1$.

**Q. Are the poles simple?**
Not needed for transcendence. The local form gives pole order $\pi+2s_y\ge1$. The $Q=-1$ discussion uses
$\pi=1$, cited from the companion.

**Q. What is the role of $V$?**
It is the relaxed count, graded by $\ell_R$; $U$ and $V$ are two evaluations of one bivariate
series. The travel block is the same in both [prop:travelinv].

**Q. How much is computer-assisted?**
For transcendence, non-D-finiteness and the natural boundary of $U$ and $V$: nothing beyond Lean
proofs. For the sign of the pairing and the poles at $-x_m$: the gate constants in the companion
(verified interval arithmetic), an interval certificate at the first twelve poles, and a
high-precision evaluation without interval arithmetic of the gate quantities at the six poles above
$\tau=5\cdot10^{-3}$. For accumulation on
arcs and at $\pm1,\pm i$-type points: landscape and Arb certificates. Transcendence of $G^T_0$ uses
none.

**Q. Is the growth rate $3/2$?**
No. $\beta_2=1.4916177871\ldots$, located by the dominant travel pole; $3/2$ is excluded.

**Q. Why is $Q=-1$ special?**
The pole sets of $U$ and $V$ are symmetric under $x\mapsto-x$, so the successor argument for
$q$-difference equations gives nothing. For $G^T_0$ in $q$ it is easy: $1-\Sigma_1\ge1$ on the
negative axis. For $U,V$ the paper gives a sketch of an arithmetic argument at roots of unity of odd
order, with details outside the paper.

**Q. Is $U$ D-algebraic?**
Open. The fixed-singularity argument does not extend: nonlinear equations can have movable
singularities, and for those the argument supplies no obstruction.

**Q. How do you know the Lean statements say what the paper says?**
I can point to the declarations named in the paper. Where the formal statement takes analytic
inputs as hypotheses, the paper says so; those inputs are not formalised.

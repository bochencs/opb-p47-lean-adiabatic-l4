# Proof of the finite-dimensional adiabatic estimates

Write $P=P(s)$, $Q=I-P$, $A=H-EI$, and $K=[P',P]$. Products denote composition. The norms are Hilbert-space operator norms. The spectral identities below hold on the open window; the uniform estimates use the gap only on $[0,1]$.

## 1. Projection geometry

Differentiating $P^2=P$ gives $P'P+PP'=P'$. Multiplication on the left by $P$ yields $PP'P=0$. Thus $P'=QP'P+PP'Q$ and $[K,P]=P'$. Differentiating $P^*=P$ makes $P'$ self-adjoint, so $K^*=-K$. For an operator $X$ with both diagonal blocks zero, $[[X,P],P]=X$. This proves uniqueness when $[X,P]=P'$.

## 2. Unitary transport

`skewFlow` constructs a propagator for a continuous skew-adjoint coefficient $G$. On $[-1,2]$ it first solves the bounded equation

$$
W'=G(s)\,\frac{W}{\max(1,\lVert W\rVert)},\qquad W(0)=I.
$$

The radial map is bounded by one and is $2$-Lipschitz (`clipBound`, `clipLip`). Compactness bounds $G$, so the Picard–Lindelöf hypotheses hold on the entire interval. Along the solution the effective coefficient is a real multiple of $G$, still skew-adjoint. Consequently $(W^*W)'=0$, giving $W^*W=I$. Finite dimensionality gives the reverse inverse. The C*-identity gives $\lVert W\rVert\le 1$, removing the cutoff.

For $G=K$, the derivative of $W^*PW$ is $W^*(P'-[K,P])W=0$. Its initial value is $P(0)$, giving $WP(0)=PW$.

## 3. Spectral regularity and the reduced inverse

We have $AP=PA=0$. If $(A+P)v=0$, applying $P$ gives $Pv=0$, and the local gap then forces $v=0$. The finite-dimensional inverse exists. `resolveAux` constructs

$$
R=(A+P)^{-1}-P,\qquad AR=RA=Q,\qquad RP=PR=0,\qquad R^*=R.
$$

Since $Rv$ lies in the complement, $g\lVert Rv\rVert\le\lVert Qv\rVert\le\lVert v\rVert$ on the run interval.

The derivative proof does **not** initially differentiate $P$ or $E$. Fix $s$, suppress its argument, and let $\Delta H=H(t)-H$, $\Delta E=E(t)-E$, $D=P(t)-P$. The eigenvalue equation and projection identities give

$$
(I-\Delta E\,R)QP(t)=-R\,\Delta H\,P(t),\qquad
QP(t)+P(t)Q=D(I+D).
$$

Both factors to be inverted approach the identity. In `sandZero`, a difference quotient proves that the derivative of $L(t)F(t)M(t)$ at a zero of $F$ is $L(s)F'(s)M(s)$ for continuous outer factors. Applying this first to the inverted eigenvalue equation, then to the second identity using the adjoint, yields

$$
P'=-RH'P-PH'R.
$$

`energySmooth` uses a continuous complex-linear functional $f$ with $f(P(s))=1$, possible because the range is nonzero. Locally $E=f(HP)/f(P)$. Thus $C^j$ regularity of $P$ implies the same regularity of $E$ and $R$ by smooth inversion. The derivative formula raises the regularity of $P$ by one whenever $j<k$. `smoothP` starts this induction at continuity.

## 4. Comparison identity

Let $c=iT$. The ODEs and skew-adjointness give $(V^*U)'=-V^*KU$. In the derivative of $V^*XU$ the Hamiltonian terms combine to $cV^*[H,X]U=cV^*KU$. Therefore

$$
\frac{d}{ds}\big(V^*XU+cV^*U\big)=V^*(X'-KX)U.
$$

The integrand is continuous. The interval-integral fundamental theorem, the two initial conditions, and $(i/T)c=-1$ give the claimed identity with the indicated factor order.

## 5. Quantitative amplitude bound

For the estimates we use a transported operator rather than a norm bound on the full comparison identity. `localFlow` first clamps time to $[-1/2,3/2]$ so a coefficient defined on the open window can be used in `skewFlow`. On the interior, `makeFrame` obtains the unitary Kato frame $W$ and proves $C^k$ regularity of $W,W^*$ by their ODEs. Set $B=PW$. Then

$$
AB=0,\qquad B(0)=P(0),\qquad B'=-RH'B,\qquad PB'=0.
$$

For any differentiable trial operator $F$, define $\mathcal D_T F=F'+iTAF$. Let $Z'=-iTEZ$, $Z(0)=I$. The physical $U$ and the phase $Z$ are unitary by the same conservation argument. Direct differentiation gives

$$
(U^*FZ)'=U^*(\mathcal D_T F)Z.
$$

If $\lVert\mathcal D_T F\rVert\le C$ on the run interval, the mean-value inequality and $s\le1$ give `waveBound`:

$$
\lVert Q(s)U(s)P(0)\rVert\le
\lVert Q(s)F(s)\rVert+C+\lVert F(0)-P(0)\rVert.
$$

Take $Y=RB'$, $\epsilon=i/T$ and $F=B+\epsilon Y$. Since $AY=B'$, the defect is $\epsilon Y'$. Each endpoint error is at most $M_1/(Tg^2)$ by $\lVert B'\rVert\le M_1/g$ and $\lVert Y\rVert\le M_1/g^2$.

Differentiating $AP=0$ and multiplying by $P$ gives $E'P=PH'P$. Since $P$ is a nonzero orthogonal projection, $|E'|\le M_1$ and $\lVert A'\rVert\le 2M_1$. Differentiating $AB=0$ twice and using $RB=0$ removes the $E''$ term:

$$
QB''=-RH''B-2RA'B',\qquad
\lVert RB''\rVert\le M_2/g^2+4M_1^2/g^3.
$$

Differentiating $AY=B'$ and $PY=0$ yields $Y'=RB''-RA'Y-P'Y$. The last two terms cost at most $2M_1^2/g^3$ and $M_1^2/g^3$, respectively, since $P'Y=-PH'RY$. Thus the coefficient is $4+2+1=7$. Substitution into `waveBound` gives

$$
\lVert Q(s)U(s)P(0)\rVert\le
\frac1T\left(\frac{2M_1}{g^2}+\frac{M_2}{g^2}+\frac{7M_1^2}{g^3}\right).
$$

## 6. Switching to arbitrary order

Start with $B_0=B$. Its derivative vanishes near both endpoints because $H'$ does. For a term with $PB_j'=0$, `nextTerm` constructs

$$
Y=RB_j',\qquad J(s)=\int_0^s W(t)^*Y'(t)\,dt,
\qquad B_{j+1}=Y-B_0J.
$$

Then $AB_{j+1}=B_j'$. Also $PB_{j+1}'=PY'-PW W^*Y'=0$. Each step loses one derivative: if $B_j$ is $C^{m+2}$, then $Y$ and $J$ are $C^{m+1}$. Near each endpoint, $Y=Y'=0$, hence $J'=0$ and $B_{j+1}'=0$. At zero, $J(0)=0$ as well, so $B_{j+1}(0)=0$; at one, $QB_{j+1}=0$.

`expandPath` adds $\epsilon^{j+1}B_{j+1}$ to the preceding trial operator. The defect telescopes because $iT\epsilon=-1$. After $k-1$ corrections the initial and final errors vanish, and the defect is $\epsilon^{k-1}B_{k-1}'$. Its coefficient is continuous on the compact run interval. A bound $C$ for its norm is chosen before $T$ and $U$, so `waveBound` gives the required final amplitude $C/T^{k-1}$ uniformly.

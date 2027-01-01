# A smaller corner error for the three-copy construction

Use the notation and hypotheses of Sections 1–3 of
[linear-energy.md](linear-energy.md)
with the explicit delay matrix in Section 2. This change gives
$$
 Q(H)=189md^2+36d^3.
 \tag{1}
$$
In particular, $d=3,\ m=3q,\ n=27q+18$ gives
$Q(H)=189(n-18)+972=189n-2430$ and
$$
 \frac{|\det H|}{n^{n/2}}=1-\frac{189}{2n}+O(n^{-2}).
$$
The same construction applies to Section 5, with $d=3s$
and $S=S_3\otimes V$. It leaves the order unchanged.

## A permutation and a Fourier factor

Write $S_3=(\omega^{xy})_{x,y\in\mathbb F_3}$,
$F=S_3/\sqrt3$ and $\delta=\omega-\omega^2=i\sqrt3$.
Use the original ordinary row and column triples and the original
extra row triples. On extra columns change the following two things
before the final Fourier transform on the copy index.

1. Within each extra column half of copy $2$ alone, multiply on
   the right by $iF^*$, where $i$ here denotes the imaginary unit.
   For $d=3s$ use $iF^*\otimes I_s$.
2. Exchange the two extra column halves of copy $0$ alone.

Neither step alters the ordinary square or the lower left border.
Step 1 preserves the required letters on the upper right border.
Indeed $S_3(iF^*)=\delta I_3$, so each formerly nonzero block
$P_l S_3$ or $-P_l^*S_3$ becomes $\delta P_l$ or $-\delta P_l^*$.
These are ternary by the coefficient formula for $P_l$.
The additional tensor factor in Section 5 is unchanged.
For step 2, each new extra column triple still contains one
column of each copy, so each ordinary row triple still contributes
only in its own copy's position. The single-entry argument on the
two borders therefore remains valid. No signs need to be absorbed
in the ordinary square.

Keeping the two sign groups in the same order on the two sides,
the transformed corner for $d=3$ is
$$
 E=\begin{pmatrix}M&J_3\otimes S_3\\
 J_3\otimes S_3&M\end{pmatrix},
 \qquad
 M_{rx,ty}=\omega^{r-t+xy}+
        \delta\omega^{2(r-t)}{\bf1}_{x=y}.
$$
Indeed copy zero gives the off-diagonal blocks, copy one gives
the first term in $M$ and copy two gives the second.
For $d=3s$ this entire corner is tensored with $V$.

## Choosing the ternary corner

Keep the off-diagonal blocks of $E$ and replace each $M$ by
$$
 D_{rx,ty}=
 \begin{cases}
 \omega^{r-t+xy},& x\ne y,\\
 \omega^{2(r-t)+1},& x=y.
 \end{cases}
$$
Call the new corner $T$, including the same tensor factor $V$
if needed. When $x=y$, divide the old and new entries by
$\omega^{r-t+x^2}$. With $h=r-t-x^2$ the two values become
$1+\delta\omega^h$ and $\omega^{1+h}$. Their squared distances
for $h=0,1,2$ are $3,0,3$, respectively. Thus
$$
 \|T-E\|_F^2=108s^2=12d^2.
$$
For comparison, if step 1 is omitted and step 2 retained, the
two diagonal blocks are sums of two third roots. Each such sum
has squared distance one from its nearest third root. This alone
gives $18d^2$.

To compute the residual Gram of $T$ take $s=1$ first.
Put $L=S_3-\operatorname{diag}(S_3)$. In Fourier coordinates
on $r,t$ the three matrices for the corner are
$$
 \begin{pmatrix}0&3S_3\\3S_3&0\end{pmatrix},
 \quad \operatorname{diag}(3L,3L),\quad 3\omega I_6.
$$
The matrix $LL^*$ has diagonal two and all its off-diagonal
entries have modulus one by the support of $L$. Hence
$\|LL^*-2I_3\|_F^2=6$. It follows directly that
$$
 \tfrac12\|TT^*-18I_{18}\|_F^2
 =\tfrac12\big(6\cdot9^2+2\cdot9^2\cdot6+6\cdot9^2\big)=972.
$$
For general $s$ the value becomes $972s^3=36d^3$ relative
to $6dI_{6d}$.

## Combining the errors

These preliminary transformations are unitary and act only on
extra columns. Thus the upper Gram error contributes
$81md^2$ to $Q$ and the mixed block contributes
$9m\|T-E\|_F^2=108md^2$, as in Section 4 of the original proof.
Adding the lower contribution proves (1).
The lower Gram error now has bounded operator norm for fixed $d$.
In the cubic trace expansion its additional mixed term is
$O(n)$ since the squared Frobenius norm of the mixed block is
$O(n)$. The logarithmic determinant expansion in that section
therefore still gives an $O(n^{-2})$ remainder.

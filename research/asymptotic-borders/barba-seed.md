# A finite matrix for the ternary Barba limit

Write $\omega=e^{2\pi i/3}$, $\delta=\omega-\omega^2$ and
$E=\mathbb Z[\omega]$. Here we give the input to the
[successive corrections](barba-limit.md). Only matrices of
order six have to be multiplied to check the construction.

## 1. The target spectrum

At orders one modulo three the upper bound comes from a Gram
matrix with one eigenvalue asymptotic to $2n$ and all others
asymptotic to $n$. To enlarge a small example while preserving
this exceptional eigenvalue, we seek a matrix $\delta Z$ of
order $c$ with one squared singular value $2c$, several zeros,
and all remaining squared singular values $c$. The left and
right null spaces will later supply the border. On each side
we need an orthogonal basis consisting of vectors with third
roots of unity as entries. We also need the large direction
to be flat, which we arrange by making it the all-ones vector.

**Lemma.** At $c=54$ there are $Z\in E^{c\times c}$ and
ternary $U,V$ of size $c\times13$ such that
$$
\begin{aligned}
 U^*U=V^*V&=cI_{13}, & U^*\mathbf1=V^*\mathbf1&=0,\\
 3ZZ^*&=cI+J-UU^*, & 3Z^*Z&=cI+J-VV^* .
\end{aligned}                                                   \tag{1}
$$
Here $J$ has every entry one. Every row of $Z$ sums to 6.
There is a split of the rows into two equal halves such that
in each column the sum over each half is divisible by $\delta$.
In particular the grand total in each half is divisible by 3.

## 2. Five small arrays and their null vectors

Use the additive group $G=\mathbb F_3^2$. Write
$t_0=0$, $t_1=(1,0)$, $t_2=(0,1)$, $t_3=(1,1)$,
$t_4=(1,-1)$. In the next display the six words on each
line are the rows of $B_{t_j}$, in order $j=0,\ldots,4$.
The symbols $0,1,b,c$ mean $0,1,-\omega,-\omega^2$.
$$
\begin{array}{c|cccccc}
 j&1&2&3&4&5&6\\ \hline
 0&01010b&1001b0&001111&111100&0c1010&c01001\\
 1&00000b&101000&100010&000110&0c0000&001100\\
 2&000101&0000b0&001100&011000&010001&c00000\\
 3&010010&100100&110000&000110&00000b&00c000\\
 4&0000bb&b0b000&1c0001&100c10&0c1010&001c01
\end{array}
$$
Take $B_{-t}=B_t$ on the first two nonzero directions and
$B_{-t}=\overline{B_t}$ on the last two. Put $M_t=3B_t-J_6$.
This common residue modulo 3 will give the column condition.

For a digit word $a$ let $[a]$ be the column with coordinates
$\omega^{a_i}$. Let $\alpha=[001011]$. The following words
specify columns of two matrices $L_t,N_t$, using the same
copy or conjugation rule for the negative frequencies.
$$
\begin{array}{c|cc|cc}
 j&\multicolumn{2}{c|}{L_{t_j}}&\multicolumn{2}{c}{N_{t_j}}\\ \hline
 0&002100&&002100&\\
 1&001011&010110&001011&022020\\
 2&001011&022020&001011&010110\\
 3&001101&002220&010101&022200\\
 4&\multicolumn{2}{c|}{\varnothing}&\multicolumn{2}{c}{\varnothing}
\end{array}
$$
Empty entries supply no columns. In each list the columns are
orthogonal, of squared norm six. At zero they are perpendicular
to $\alpha$. The identities to verify are
$$
\begin{aligned}
 M_tM_t^*&=18I+3\,\mathbf1_{t=0}\alpha\alpha^*-3L_tL_t^*,\\
 M_t^*M_t&=18I+3\,\mathbf1_{t=0}\alpha\alpha^*-3N_tN_t^* .
\end{aligned}                                                   \tag{2}
$$
They follow by multiplication of the two displays. In detail,
for either $B=B_t$ or $B_t^*$ use the row sums $s_i$ of $B$.
The entry to compare with the right hand side divided by 3 is
$$
            3\sum_\ell B_{i\ell}\overline{B_{j\ell}}
                         -s_i-\overline{s_j}+2 .
$$
For example, for $B_{t_1}$ the first two rows have disjoint
supports and sums $-\omega,2$. This gives $\omega$ in position
$(1,2)$, equal to $-(1+\omega^2)$ from the two left columns.
At zero the array also gives $M_0\alpha=6\alpha$.

## 3. Fourier synthesis over nine points

Let $P=\operatorname{diag}(\alpha)$ and
$\chi_t(x)=\omega^{t\cdot x}$. In blocks of order six set
$$
 Z_{xy}=P^*\left(\frac19\sum_{t\in G}
                   \chi_t(x-y)M_t\right)P,\qquad x,y\in G .
                                                               \tag{3}
$$
We check integrality **before** using the spectrum.
The $-J_6$ term contributes only when $x=y$, where it is
integral. For the remaining term it suffices to check
$\sum_t\chi_t(z)B_t\equiv0\bmod 3E$. At $z=0$ direct addition
of the first display gives
$$
 \frac13\sum_t B_t=
 \begin{pmatrix}
 0&1&0&1&1&1-\omega\\
 2&0&1&1&-\omega&0\\
 2&1&1&1&1&1\\
 1&1&1&2&2&0\\
 0&2+\omega&1&0&1&1\\
 1+\omega&0&2&1&0&1
 \end{pmatrix}.
$$
For any $z$, the change from $z=0$ is divisible by 3 in
each opposite pair. Indeed $B_t-B_{-t}$ is divisible by
$\delta$, and the two multipliers $\chi_{\pm t}(z)-1$
are both divisible by $\delta$ with sum divisible by 3.
Use $\delta^2=-3$. This proves $Z$ is over $E$.

On the space $\chi_t\otimes\mathbb C^6$ the matrix in (3)
acts by $P^*M_tP$. For $U$ take all columns
$\chi_t\otimes P^*u$ for $u$ a column of $L_t$, and for
$V$ use $N_t$ in the same way. Their counts are
$1+6\cdot2=13$. Orthogonality of the characters gives the
first line of (1). In the second line each null column
contributes nine times its internal outer product on its
frequency. Likewise $J$ acts only at zero and there as $9J_6$.
Thus (2) proves the second line of (1).

Finally $P^*M_0P$ has all row sums six. In a fixed column,
summing over the nine row points with a fixed internal index
gives the corresponding entry of $P^*M_0P$. It is $-1$
modulo $\delta$, since $P\equiv I\bmod\delta$. Use the first
three internal indices at all points for one half and the
last three for the other. Each column sum over a half is
then zero modulo $\delta$, as required.

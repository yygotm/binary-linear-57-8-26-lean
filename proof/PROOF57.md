# Nonexistence of a binary linear [57,8,26] code

**Theorem 1.** Every eight-dimensional subspace of $`\mathbb F_2^{57}`$ has a nonzero word of weight less than 26. Consequently $`n_2(8,26)=58`$, where the distance in the definition of $`n_2`$ is a lower bound. Zero coordinates and repeated columns are allowed in the statement.

**External inputs.** We use van Tilborg's $`n_2(7,26)=56`$ (only its lower bound), and H. Shimizu, *Nonexistence of a binary linear code of length 60, dimension 8 and minimum distance at least 28*, including its dimension-seven bounds $`n_2(7,28)\ge59,\ n_2(7,14)\ge32`$. The length-60 theorem is available unconditionally as `Binary60.noCode60_unconditional`. A single CodeTables construction supplies the reverse inequality at length 58. We use the binary Griesmer and sphere-packing bounds, ordinary and block MacWilliams identities, the normal forms and Gauss sums of binary quadratic forms, Witt extension, character orthogonality and bipartite matching/cover duality. Bouyukliev, Jaffe and Vavrek determined the dimension-eight values by classification. Their lower bound does not enter this proof. [van Tilborg, Thm. 3.6, p. 203](https://doi.org/10.1016/0012-365X%2881%2990166-7) · [1979 technical report on length 55](https://pure.tue.nl/ws/portalfiles/portal/1760600/252962.pdf) · [length-60 paper](https://github.com/yygotm/binary-linear-60-8-28-lean/blob/61fd95b7c12e0359b2f3acf9ad221d759f744fa7/proof/PROOF.md) · [CodeTables construction](https://www.codetables.de/BKLC/BKLC.php?q=2&n=58&k=8) · [classification](https://doi.org/10.1109/18.850690).

**Acknowledgement.** The following ideas come from **S. Kurz's unpublished notes (private communication)**: splitting by the radical and by totally singular spaces, using a five-point frame and its Walsh description, and changing columns to pass to length 60. The cited length-60 proof acknowledges the same source for divisibility, local moments, the auxiliary code and the use of low-weight cubics. The notes also motivated testing an upper weight bound in three branches. The argument below derives the bounds it uses. It takes no LP certificate or configuration list from the notes.

**How to check the finite steps.** Run `python -B verify_all.py` from this document's directory, or pass the full path to the script from any other directory. The standard-library checks use integer elimination, Krawtchouk coefficients, fixed quadratic models, unordered height partitions and rational multipliers. Where a model stands for several isometric choices, the reduction to that model is proved in the text. The nonexistence argument uses no exhaustive list of candidate codes, column sets or extensions of subcodes. The last check evaluates all messages of one specified positive example.

The proof first disposes of the balanced quadratic form (Section 2), then obtains an upper bound of 44 for the remaining five cases (Section 3). The five-point frame resolves 96 in Sections 4–5. After the common shortening argument, Sections 7–9 treat 144, 136 and 120. The elliptic six-dimensional quotient at 112 occupies Sections 10–18.

## 1. Normalization, moments and polarization

Suppose a code of the stated parameters exists. Puncture any coordinate and append parity. Puncturing is injective and decreases distance by at most one, so parity restores the even lower bound.
If a coordinate of the resulting code is zero, delete it and shorten at an active coordinate. If two columns coincide, take their common kernel and delete both.
Either operation gives a forbidden $`[55,7,\ge26]`$. Hence the even code is projective: its 57 columns are distinct nonzero linear functionals on its message space $`M`$.

For a **nonzero** word of weight $`w<2d`$, restriction outside its support has kernel its span and gives distance at least $`d-\lfloor w/2\rfloor`$: of the two representatives, one has inside weight at most $`\lfloor w/2\rfloor`$.
Write $`g(k,d)=\sum_{i=0}^{k-1}\lceil d/2^i\rceil`$. A nonzero Boolean polynomial of degree at most $`j`$ on $`h`$ variables has weight at least $`2^{h-j}`$: fix the complement of a highest-degree monomial and sum over its variables modulo two.

Put $`q=w/2\bmod2`$, $`B(x,y)=|\operatorname{supp}x\cap\operatorname{supp}y|\bmod2`$, $`R=\operatorname{rad}B,\ r=\dim R,\ \delta=|\{q=0\}|`$, counting zero.
Translation by a radical vector of value one interchanges the levels. Otherwise $`q`$ descends, and a nondegenerate quotient of rank $`2j>0`$ has Gauss sum of magnitude $`2^j`$.
Thus $`\delta=128`$ in the first case, $`128\pm2^{7-j}`$ in the second, and 256 for the zero form.
The latter contradicts $`g(8,28)=58`$. For 192 the hyperbolic plane quotient gives a seven-dimensional singular subspace, as does the kernel for 128 with $`r=8`$; either contradicts the dimension-seven bound at 28.

A six-dimensional totally singular $`U`$ suffices for a transfer. Append all three nonzero elements of its annihilator: the weight increment is zero on $`U`$, two elsewhere.
This gives $`[60,8,\ge28]`$, contrary to the external theorem. Such a $`U`$ exists for 160 (lift a singular plane of the hyperbolic four-space), for 128 with $`r=6`$ (extend the five-dimensional singular radical kernel by a zero outside it), and for 64 (the radical itself).
Thus the candidates left are $`96,112,120,128,136,144`$; at 128 only $`r=2,4`$ remain. At 96 the quotient is elliptic of dimension four, at 112/144 elliptic/hyperbolic of dimension six, and at 120/136 elliptic/hyperbolic of dimension eight.

Write $`A_i`$ for the number of codewords of weight $`i`$, and $`S_j=\sum_x w(x)^j`$. We call $`q=0`$ singular, $`q=1`$ nonsingular, and words of $`R`$ radical words (or roots). The effective length of a subspace counts coordinates active on it. A period of a function on a subspace means a translation preserving its value there. For a finite binary space the unnormalized transform is $`\widehat H(\xi)=\sum_x H(x)(-1)^{\xi(x)}`$; on a nondegenerate quotient we identify $`\xi`$ with its representing vector under $`B`$.

Let $`B_3`$ count unordered triples of columns with zero sum, called lines. Counting independent column evaluations gives the first three raw moments on a projective $`[n,k]`$:
```math
 S_1=2^{k-1}n,\quad S_2=2^{k-2}n(n+1),\quad S_3=2^{k-3}\{n^2(n+3)-6B_3\}. \tag{1}
```
A dependent triple has no simultaneous all-one evaluation. Set $`t=(w-26)/2`$, $`T=(w-28+2q)/4,\ f=T\bmod2`$; $`t=2T+1-q`$ including at zero, where $`t=-13,T=-7`$. We call $`T(x)`$ the height of $`x`$.
For $`c\ne0`$, set $`\tau=t(c)`$. Pair $`x,x+c`$, with entries $`u=t(x),v=t(x+c)`$, omitting $`\{0,c\}`$ unless specified.
Write $`\lambda(c)`$ for the number of lines outside the support of $`c`$. With $`b`$ the outside weight, $`u+v=b+(w(c)-52)/2`$.
Apply (1) to the outside columns on $`M/\langle c\rangle`$, remove the trivial pair, and subtract the individual moments from the square and cube of $`u+v`$.
This gives
```math
 \sum_{x\ne0}(t,t^2,t^3)=(333,1143,6117-24B_3),\qquad
 P=\sum uv=240-19\tau,\quad \sum uv(u+v)=13\tau^2-329\tau+1840+8B_3-32\lambda(c). \tag{2}
```
In particular
```math
 L=\sum uv(u+v-2)=13\tau^2-291\tau+1360+8B_3-32\lambda(c)\ge0. \tag{3}
```
The identity is algebraic; the numerical substitutions in the verifier are checks. Only a pair $`(1,1)`$ contributes less to $`L`$ than to $`P`$, by one. Thus $`L\ge P-\#\{\text{both odd}\}`$.

Nonnegativity of $`P`$ bounds weights by 50. At 50 the outside residual is the full seven-space.
Since $`B(c,x)=b\bmod2,\ q(c)=1`$, the 63 nontrivial even-$`b`$ pairs are mixed and the 64 odd-$`b`$ pairs are unmixed.
Thus $`(\delta-64)/2\le P=12`$, forcing $`\delta=64`$. Even within this candidate one gets a contradiction directly.
Its singular words are the radical. Their off-zero $`t`$-sum is at most $`(32\cdot57-26\cdot63)/2=93`$. In the 63 mixed pairs the sums $`u+v=b-1`$ total $`\binom72+3\binom74+5\binom76=161`$.
Each odd entry is on the radical and at least one. The even entries therefore sum to at least 68, forcing $`P\ge68`$. Hence $`w\le48`$. If $`B_3\le10`$, (3) excludes $`8\le\tau\le11`$.
At $`\tau=7`$, $`P=107,\ L\le40`$. Off the radical at most $`(\delta-66)/2\le39`$ pairs are both odd, so $`L\ge68`$; on the radical all pairs have matching parity and at most 71 are both odd, so $`L\ge2(107-71)`$.
With $`0\le t\le6`$, write $`n_i=\#\{x\ne0:t=i\}`$. From $`\sum t(6-t)=855`$ and the $`\delta-1`$ odd entries, $`n_3+2(n_2+n_4)=(860-5\delta)/4\ge35`$.
Hence $`\sum t(t-1)(6-t)=8n_2+18n_3+24n_4+20n_5\ge140`$, whereas (2) gives $`24B_3-114\le126`$. We have proved $`B_3\ge11`$.

In binary coordinates $`f=1+\sigma_4+\sigma_2`$, with $`\sigma_i`$ the elementary symmetric polynomials in the code bits. Its fourth polarization is
```math
 B_{12}B_{34}+B_{13}B_{24}+B_{14}B_{23}. \tag{4}
```
Indeed on the even-weight basis $`e_i+e_n`$ the top part is $`\sigma_4`$ (the extra $`\sigma_1\sigma_3=\sigma_3`$ in the Boolean ring).
Both sides are alternating and agree on distinct basis vectors. On splitting off $`R`$, coefficients of radical degree three, two and one have quotient degree at most zero, one and two, respectively.
In symplectic coordinates the quartic part is $`\sum_{i<j}u_i u_j,\ u_i=x_{2i-1}x_{2i}`$.

Write $`E_i=\{q=i,f=1\}`$. Expanding XOR modulo four, only disjoint quartic monomials covering eight variables contribute to $`|E_0|+|E_1|\bmod4`$: there are three pairs at rank eight and none otherwise, giving 2 and 0 respectively.
The indicators $`f(1+q),fq`$ have degree at most six, so both supports have even size and vector sum zero.
For distinct indices $`j,k`$, the $`(j,k)`$-entry of $`M_i=\sum_{x\in E_i}xx^\top`$ over $`\mathbb F_2`$ is the coefficient in $`1_{E_i}`$ of the degree-six monomial on the other six variables. The diagonal entries vanish because $`x_j^2=x_j`$ and the vector sum is zero. The degree-six part is $`\sum_{a<b<c}u_a u_b u_c`$.
At rank six $`M_i`$ has rank two and image $`R`$, so size at least four; equality gives an affine plane parallel to $`R`$.
At rank eight $`M_i=B^{-1}`$. Since $`0\in E_0`$, spanning and the zero sum give $`|E_0|\ge10`$.
At equality its nine nonzero evaluation columns identify the space with the even nine-space, with dot product $`B`$.
The projection is $`I+J`$ ($`J`$ all ones), so all nine points evaluate to weight eight. Half-weight agrees with $`q`$ there and hence everywhere by polarization.
Its sign sum is $`\Re(1+i)^9=16`$, ruling out equality at 120. Similarly $`|E_1|\ge10`$; at equality the nondegenerate two-dimensional check space has basis $`\mathbf1,d`$ with odd $`d`$.
The orthogonal projection onto this two-dimensional check space has entries $`1+d_i+d_j`$. Adding $`I`$ gives the projection onto the evaluation space, so the two projections agree off the diagonal. Each class of equal $`d_i`$ consists of mutually nonorthogonal points, with zero sum, orthogonal to the other class.
Each class size $`s`$ is odd and $`s+\binom s2=0\bmod2`$; the sizes are 3 and 7. The half-weight form on the two even blocks agrees with $`q`$ and has sign sum $`-16`$, excluding equality at 136.

At rank four the degree-six part vanishes, so any nonempty $`E_i`$ has size at least eight. For completeness at 96, if $`E_1`$ were empty, the ten nonsingular quotient points affinely span, forcing the radical quadratic and cubic coefficients to vanish.
Each coefficient of the radical linear part is quadratic, supported on the six singular points. A weight-four flat cannot lie there (the five nonzero points have only their full dependence), so a nonzero coefficient occupies all six.
This gives weight eight on each of six fibres. Here $`m`$ counts coordinates **whose restriction to $`R`$ is zero**; $`m\le4`$ by $`g(4,28)=53`$.
For the five nonzero singular quotient points $`z_i`$, let $`a(z_i)`$ count the ones among these $`m`$ coordinates at $`z_i`$. Each of the $`m`$ columns is one at two or four of the five points, so $`\sum_i a(z_i)\le4m`$. Adding the radical height sum $`9-2m`$ and the five fibre sums $`2-2m+4a(z_i)`$ gives at most $`19+4m\le35`$ for the sum of the nonzero singular words' heights.
Including zero gives at most 36 support points. If the linear part vanishes, all 15 nonzero radical heights are odd, contradicting $`9-2m\le9`$.
Thus $`|E_1|\ge8`$ here.

We will also use the six-dimensional version: if $`f`$ descends to a six-space with nondegenerate $`B`$, its quartic part in (4) gives a support with even size, vector sum zero and second moment matrix $`B^{-1}`$, by complementary monomials.
It contains the origin and spans, so has at least eight points. This is a support bound for the **descended** function.

## 2. The balanced quadratic form

Suppose $`\delta=128`$. For $`c\in R,\ q(c)=1`$, every nontrivial pair contains one singular and one nonsingular word.
The residual is even, and $`w(c)+2b\ge54`$. It has dimension seven since $`w(c)\le48`$ gives $`b>0`$.
Weight 26 would give $`[31,7,\ge14]`$. Weight 34 gives $`[23,7,\ge10]`$; Griesmer forces 10, whose residual extends by parity to $`[14,6,\ge6]`$.
Griesmer forces 6, whose residual violates sphere packing at $`[8,5,\ge3]`$. Weight 42 gives $`[15,7,\ge6]`$, then $`[9,6,\ge3]`$, again impossible.
Weight 46 gives an even $`[11,7,\ge4]`$: a check matrix with first row all ones has at most eight distinct columns.
Only 30 and 38 remain.

Their even residuals $`[27,7,\ge12]`$, $`[19,7,\ge8]`$ are doubly even. At length 27 weights 14,18,22 would give impossible residuals of lengths 13,9,5 and dimension six at distances 5,3,1; at length 19 weights 10,14 give the latter two.
Only 26 or 18, respectively, could violate divisibility. The sums of $`(w-d)/2`$ over nonzero words are 102 and 100, bounding their counts by $`102/7,100/5`$, both less than the minimum support 32 of a nonzero quadratic on seven variables.
Thus $`w(x)+w(x+c)=w(c)+2b\equiv6\bmod8`$, and $`q(x)+q(x+c)=1`$ as integers implies $`T(x)+T(x+c)`$ even.
These $`c`$'s are periods of $`f`$. They span $`R`$, since every vector in the kernel of the nonzero linear $`q|_R`$ is the sum of two value-one vectors.
Hence $`f`$ is constant on radical cosets and is one on $`R`$.

For $`r=4`$ let the three-dimensional kernel of $`q|_R`$ have effective length $`s`$. Its seven nonzero heights are positive and sum to $`s-49`$.
The other eight words average at most $`s/2+(57-s)`$, and have weights at least 30. Thus $`s\le54`$, incompatible with $`s-49\ge7`$.

For $`r=2`$, call a column constant if it vanishes on $`R`$; write $`m`$ for their number and $`a(z)`$ for their weight on $`z\in M/R`$.
Each nonzero fibre has two words of each $`q`$-value and total height $`v=a+(3-m)/2`$. If $`w_0`$ is the weight of the unique singular nonzero radical word and $`j`$ counts radical words of weight 38, their weight sum gives $`m=27-4j-w_0/2`$.
The four heights have common parity so $`v`$ is even. The linear parity of $`a`$ is constant on all nonzero $`z`$, hence zero; $`m=3\bmod4,\ 8\mid w_0`$.
The 63 both-odd pairs of the singular radical word give $`240-19(w_0-26)/2\ge63`$. Thus $`w_0=32,40`$, $`m=3,7,11`$.
On $`f=1`$ away from zero, $`a\ge(m+5)/2`$. Section 1 gives at least seven such points, excluding $`m=3`$.

Let $`\eta=q|_R`$ and $`s_\xi(z)`$ be the sum of the signs of columns restricting to nonzero $`\xi`$, evaluated on a linear lift of $`z`$; their number is $`m_\xi`$.
The four-point transform of $`w=28-2q+4T`$ gives $`\widehat T_z(\xi)=-s_\xi(z)/2-1_{\xi=\eta}(-1)^{q(z)}`$, where $`q(z)`$ refers to the lift.
For a column $`p`$ in the $`\xi`$-group, its phase is $`(-1)^{p(\tilde z)}`$ as a function of $`z`$, where $`\tilde z`$ is the chosen linear lift. Two columns with the same phase agree on the section and on $`R`$, hence agree on $`M`$. Projectivity makes these characters distinct, so orthogonality gives $`\sum_{z\ne0}s_\xi(z)^2=64m_\xi-m_\xi^2`$. At $`m=7`$ the evaluation is injective, hence the even seven-space.
All seven weight-six points must have $`f=1`$. At $`a=2,4,6`$ the height partitions are respectively all zero, a single two, and all ones.
For $`\xi\ne0,\eta`$ this requires $`64m_\xi-m_\xi^2=35\cdot16=560`$, impossible over the integers.

At $`m=11`$ the three radical weights are $`32,30,30`$, with multiplicities $`m_\eta=14`$ and the other two 16.
Evaluation gives a projective even $`[11,6,\ge4]`$. The first two moments give counts $`26-x,24+3x,13-3x,x`$ at $`a=4,6,8,10`$.
Write $`N_8,N_{10}`$ for the counts with $`f=1`$; their sum is at least seven. At $`a=4,6`$ the two squared sign sums for $`\xi\ne0,\eta`$ total 0,32.
At $`a=8`$ they total 0 for $`f=1`$, at most 128 otherwise, attained only by a single four. At $`a=10`$ the corresponding bounds are 32 and 160: in the even partition $`4+2`$ only one nontrivial coefficient has magnitude six, the others two; $`2+2+2`$ gives less.
Parseval now reads
```math
 1536\le2432-128(x+N_8+N_{10})\le1536-128x.
```
Hence $`x=0,N_8=7`$ and all six other weight-eight fibres have a single four. Placing every single two or four at $`q=1`$ minimizes $`\sum t^3`$ at $`43+26\cdot2+24\cdot66+7\cdot70+6\cdot514=5253`$.
Moving one to $`q=0`$ costs 60 or 216 respectively. A four there would imply $`B_3\le27`$. For a word $`y`$ of weight 44 or 42, $`y\notin R`$; exactly 64 of the 128 pairs are mixed.
At 44 the trivial pair is singular-singular, giving $`(126-64)/2=31`$ both-odd nontrivial pairs; at 42 it is mixed, giving $`(127-63)/2=32`$.
Thus (3) at 44 gives $`69-31\le-206+8B_3`$, impossible. All six fours have weight 42, implying $`88-32\le-136+8B_3`$, or $`B_3\ge24`$.
If $`N`$ single twos are singular, (2) gives $`B_3=36-5N/2`$. At frequency $`\eta`$, a fibre of zeros or ones has $`|s_\eta|=2`$; a single $`k`$ has magnitude $`2k-2`$ or $`2k+2`$ according as its word is nonsingular or singular.
Parseval gives $`444+32N=64\cdot14-14^2=700`$. Then $`N=8,\ B_3=16`$, a contradiction.

## 3. No weights above 44 in the five remaining cases

The exclusion of 64 by the length-60 theorem and of 128 in Section 2 precedes this bound. Fix $`c`$ of weight $`n=48,46`$. Here $`D`$ denotes its residual code and $`b`$ denotes residual weight.
Its projective residual $`D`$ has dimension seven, length $`57-n`$, and for its nonzero words
```math
 u+v=b-(52-n)/2,\qquad \sum uv=31\ (n=48),\quad 50\ (n=46). \tag{5}
```
Thus its minimum distance is at least 2 or 3. It has an odd word: otherwise $`B(c,x)=b\bmod2=0`$; at 46 translation then forces 128, and at 48 the $`(\delta-2)/2\ge47`$ both-odd pairs exceed 31.
Take linear coordinates $`(z,y)\in\mathbb F_2^6\times\mathbb F_2`$ with $`y=b\bmod2`$. Changing a linear lift by $`\ell(z,y)c`$ changes $`q`$ by $`(q(c)+y)\ell`$.
The two layers of a quadratic differ by an affine function. At 48 one can therefore take the section value $`q_0=Q(z)`$, $`Q(0)=0`$; at 46 take $`q_0=Q(z)+(1-y)Q(0)`$.
The layer with matching parities has value $`Q`$, each pair in the other layer contributes exactly one zero of the quadratic form. Thus $`N=|\{Q=0\}|=(\delta-64)/2`$.
The quartic part $`P_4`$ of the lifted $`f`$ is fixed by (4).

At 48 the three nonzero labels in the two-row check matrix have positive multiplicities $`i,j,k`$: all three block parities agree and an odd word exists.
Any two lengths sum to at least three by projectivity. Omit the last bit of each block and restore it by block parity $`y`$.
On the even layer a weight-two word requires $`Q=1`$; the shared-last-position basis and its pair sums determine $`Q`$ within each block.
Only cross terms vary. For $`z\ne0,Q=0`$ there the two odd entries cost at least $`b-3`$, otherwise allow zero.
If $`N=36,40`$ this already costs at least $`N-1>31`$, since $`b\ge4`$ at each nonzero zero. For the other $`N`$, the full frequency table at cost at most 31 is:

|Lengths|Triples $`(N,\text{cost},\text{count})`$|
|---|---|
|126,135,225|none|
|144|(16,19,6), (24,27,9)|
|234|(16,27,18)|
|333|(16,27,36), (28,27,1)|

At 46 the four-row check matrix uses eleven different nonzero columns. The four omitted points are independent or have a single relation of length three or four.
In a basis they are respectively $`1,2,4,8;\ 1,2,3,4;\ 1,2,4,7`$ in binary notation. On the odd layer $`b=3`$ forces $`Q=1`$, linear equations on 22 coefficients.
A zero on this layer costs at least $`b-4`$. The three solution spaces have free dimensions 9,10,9; the surviving counts for $`\delta=96,112,120`$ are $`(37,106,13),(47,248,4),(49,102,0)`$; for 136 and 144 all are zero.

For every fixed form and point let $`S=b-(52-n)/2`$ and $`C_x(j)`$ minimize $`u(S-u)`$ over $`0\le u\le S,\ u\equiv1-q_0\bmod2,\ \lfloor u/2\rfloor\equiv j\bmod2`$.
At zero only $`j=1`$ has cost zero. Any genuine section has $`f=P_4+g,\deg g\le3`$; its total minimum cost cannot exceed (5).
Add the cheaper costs first. Eliminate the evaluation rows of all square-free monomials of degree at most three with their preferred bits $`j+P_4`$.
A zero row sum with odd preferred sum forces at least one reversal on its contributing points. Add their smallest remaining cost difference and subtract it from each of those differences.
Repeat, deleting zero differences. No point is charged beyond its original difference. Allowing cost 10000 for impossible choices only weakens the bound. `checks2/dual_cost.py` exceeds 31 on all 70 forms and 50 on all 606.
Hence $`w\le44`$ in these five cases.

## 4. The elliptic four-space: the full radical length

At $`\delta=96`$, let $`V=M/R`$. Its five nonzero singular points $`a_i`$ have pairwise product one (Witt index one).
Pairing a proper subsum with a point inside and outside shows that their only relation is their full sum.
They are an affine basis and the other ten points are $`a_i+a_j`$. We first exclude effective radical length 57, using only the weight bound 48.
Each nonzero radical frequency has column multiplicity $`m_\xi\le8`$ by $`g(3,28)=49`$. Each fibre averages $`57/2`$: the singular nonzero fibres have height sum two, the nonsingular ones ten.
For nonzero $`\xi`$, $`\widehat T=-2s_\xi`$ where $`s_\xi`$ is the column sign sum. A singular fibre has either one two or two ones.
The parity of $`s_\xi`$ is fixed by $`m_\xi`$, so all five have the same type, and in the latter case their two-point differences agree.

**One two.** Choose lifts $`y_i`$ at the peaks and set $`\rho=\sum y_i`$. Every one of their five sign sums is $`-1`$. Counting ones in the five bits modulo two gives $`m_\xi\equiv3\pmod4`$ on $`\rho^\perp`$, $`1\pmod4`$ outside. If $`\rho=0`$, just three frequencies have multiplicity seven and the rest three; a nonzero radical word killing the three has weight 24. Otherwise use baseline multiplicities three inside, one outside. Seven frequencies have four extra copies. They evaluate to a $`[7,4,\ge3]`$, with weight at least five at $`\rho`$ (baseline weights eight at $`\rho`$, sixteen elsewhere). Its three-row check matrix uses all nonzero columns, so contains the all-one word in its kernel. Complementation rules out weights five and six. Thus $`\rho`$ has weight seven and $`m_\xi=3`$ at the seven nonzero frequencies of $`\rho^\perp`$.

The five restrictions of $`f`$ vanish; (4) and affine spanning make all restrictions radical-affine.
On a nonsingular fibre with $`f\ne0`$, its weight is eight, $`T=f+2\,1_b`$, so at most one frequency has $`|s_\xi|>1`$.
In each of the seven triples of columns the five bit positions each have one zero, and row weights are even.
The zero counts per row are 3,1,1. The edges $`ij`$ for which $`s_\xi(y_i+y_j)=3`$ thus form a triangle (otherwise the sum is $`-1`$).
Let $`N_{ij}`$ count triangles through an edge. On $`f\ne0`$, $`N_{ij}\le1`$. On $`f=0`$, $`T/2`$ has sum five; summing on the quotient by $`\rho`$ gives nonzero-frequency coefficients $`1,-3`$ and value $`(3-N_{ij})/2`$ at zero.
Thus each $`N_{ij}=0,1,3`$. They sum to 21 and each vertex has even weighted degree. Six edges of weight three would leave three ones and a zero, giving an odd degree.
Seven would leave a triangle of zero edges, forcing every counted triangle to contain the edge between the two outside vertices.
Its count would be seven. This exhausts the possibilities.

**Two ones.** Write $`v`$ for their common difference, $`J=v^\perp`$; choose the affine section with lifts $`y_i`$ at one endpoint. Its origin lift is $`\rho=\sum y_i`$. With $`h_*=1_{\{0,v\}}`$, (4) gives $`f_z=h_*+L_z+c_z,\ \deg_z L_z\le2,\ \sum_z c_z=1\bmod2`$ (the nondegenerate quotient contributes the full quartic monomial). The preceding multiplicity congruence holds on $`J\setminus0`$. Outside $`J`$ each bit is balanced and the joint bit parity is $`\xi(\rho)`$; $`5m_\xi/2`$ is even, hence $`m_\xi=0,4,8`$. In the affine section a nonsingular lift is $`y_i+y_j+\rho`$. The two individual bit weights agree, so their XOR has even weight. Its sign sum is $`m_\xi\bmod4`$ before the section sign. Using $`|s_\xi|\le5`$ gives
```math
 \widehat T\in\{2,-6,10\}\quad(0\ne\xi\in J),\qquad
 \widehat T\in\{0,\pm8\}\quad(\xi\notin J). \tag{6}
```
On the radical fibre add eight at $`x=\rho`$, replacing $`-7`$ by one. The corrected $`T_R`$ sums to ten with unchanged parity, its coefficient $`2(4-m_\xi)(-1)^{\xi(\rho)}`$ satisfies (6) without 10.

Write $`T=h+2k`$ with $`h=h_*+L+c\bmod2`$ bit-valued, and let $`F`$ count nonzero coefficients outside $`J`$. The four possible weights of $`h`$ give these alternatives.

- At ten, $`k=0,F=0`$. At eight, $`L\notin J`$ and $`k`$ is a point. On $`J\setminus0`$, $`\hat h=0`$ forces the point into $`\{0,v\}`$; the outside coefficients require the endpoint with $`h=0`$. Only $`L`$ survives, with coefficient $`-8(-1)^c`$.
- At six, $`h=(1-L)-h_*`$, $`0\ne L\in J`$. Outside $`J`$, $`\hat h=0,|2\hat k|\le4`$, so $`F=0`$ and $`k`$ is a $`v`$-pair. For the radical, $`\hat h(L)=6`$ and the absence of 10 force the pair onto $`L=1`$.
- At two, $`h=h_*`$ and $`k`$ sums to four with transform $`0,\pm4`$. Extremal coefficients are precisely the annihilator of the differences of its support; inversion makes $`k`$ constant on a flat of size 1,2,4. On a nonsingular fibre $`T\le5`$ rules out one. A two-point support of difference other than $`v`$ gives $`F=4`$ and two heights at least four; otherwise $`F\le2`$. On the radical, the nonzero coefficients of $`k`$ on $`J\setminus0`$ can only be $`-4`$, so the annihilator meets $`J`$ in dimension at most one. The support is a plane avoiding $`0,v`$; its two nonzero outside coefficients have opposite signs. Since $`h(\rho)=1`$, $`\rho=0`$ or $`v`$, and outside $`J`$ the multiplicities include one zero and one eight, all others four.

Distinct phases give $`\sum_zs_\xi(z)^2=16m_\xi`$. Outside $`J`$ the radical contributes $`m_\xi^2`$, the five singular fibres zero, and each other nonzero contribution is sixteen.
Thus the required total $`F`$ is $`\sum_{\xi\notin J}(16m_\xi-m_\xi^2)/16`$. Reading the radical heights in the four cases and subtracting the singular weights from (2) gives:

|Radical $`h`$-weight|Radical $`A_{28},A_{32},A_{36}`$ off zero|Required $`F`$|Nonsingular $`\sum T^2,\sum T^3+3B_3`$|
|---:|---|---|---|
|2|10,1,4|22|216,655|
|6|8,5,2|24|220,673|
|8|7,7,1|21 or 25|222,682|
|10|6,9,0|24|224,691|

Let $`b`$ count nonsingular fibres with $`F=4`$. A height at least four there gives weight 42 or 46 and only 16 both-odd pairs, hence (3) gives $`B_3\ge26`$.
If $`b\ge3`$, at least six such heights give $`\sum T^3\ge3\sum T^2-200+144`$ since $`\sum T=100`$, contradicting each row.
Thus $`b\le2,\ \sum F\le24`$; each nonzero $`L_z`$ reduces this last upper bound by at least one.
If $`L_0\ne0`$, its quadratic components and the five vanishing values force at least three nonsingular nonzero $`L_z`$, excluding the rows requiring 24.
In the first row $`L_0=c_0=0`$; odd $`\sum c_z`$ forces a nonsingular $`c_z=1`$, then $`L_z\ne0`$ to avoid weight fourteen.
At least four must be nonzero, giving at most 20. In the eight-row only 21 could remain: equality requires $`b=2`$, three nonzero $`L_z`$ all with $`F=1`$.
A quadratic component supported on the resulting four points must take one on all four, so the three $`L_z=L_0`$.
The total 21 requires $`m_{L_0}=0`$, impossible with their nonzero coefficient at $`L_0`$. This excludes radical length 57.

## 5. Completing the five-point frame argument

Use the five points of Section 4 to define $`f_i(a_j)=1-1_{i=j}`$ in $`R^\circ\subset M^*`$, the annihilator of $`R`$.
These are well-defined and have just their full relation. Their combined weight $`v`$ is 0 on $`R`$, 4 on the five singular fibres, 2 on the other ten.
Appending one of each gives a doubly even **$`[62,8,\ge28]`$** code $`D`$: the original coordinates retain injectivity, $`w_D=w+v`$, and the weight on $`v=4`$ is at least 32.
Every original constant column is a frame point $`f_i`$ or an edge $`f_i+f_j`$. Let $`I,G`$ be their index and edge sets, $`a=|I|,b=|G|,\ s=5+a+b,\ N=62-s`$. Thus $`s`$ counts coordinates of $`D`$ vanishing on $`R`$, and $`N`$ counts the remaining coordinates.
On the $`j`$-th singular point the number of vanishing columns of $`D`$ inside $`R^\circ`$ is $`p_j=1+1_{j\in I}+\#\{e\in G:j\notin e\}`$.
The frame checker compares the values of this formula with specified profiles. The radical weight sum gives $`8N\ge15\cdot28`$, so $`N\ge53`$. Over the fibre of $`a_j`$, the mean weight in $`D`$ is $`N/2+s-p_j`$: the $`N`$ coordinates active on $`R`$ are balanced, and $`s-p_j`$ constant coordinates are one. The four appended ones contribute four to that mean. The original words on this fibre are nonzero and singular, so their mean $`N/2+s-p_j-4`$ is at least 28. Thus $`s\ge2+2p_j`$.

If $`j\in I`$, remove $`f_j`$ from the original code and add the four $`f_i+f_j,\ i\ne j`$. The increment is $`v`$ or $`4-v`$ according as $`f_j=0,1`$.
It is two on every nonsingular word, nonnegative elsewhere. This injective map gives the forbidden length 60.
Thus $`a=0`$. With two or four edges the singular mean requires minimum degree one or two, impossible by degree sum; no edges would give the full length excluded in Section 4.
Up to relabelling the remaining edges are $`AB`$, or $`AB,AC,DE`$ (minimum degree one and degree sum six in the latter case).

Shorten at $`AB`$. The resulting seven-space $`M'`$ has length 56; its quotient by $`R`$ has basis $`a_C,a_D,a_E`$, and $`\gamma=a_C+a_D+a_E`$ is nonsingular and radical for the restricted polar form.
The three basis fibres have mean $`56/2`$ or $`54/2+1`$, hence consist entirely of weight 28. The $`\gamma`$-fibre also has mean 28.
Choose three lifts and let $`y`$ be their sum. Then $`h(r)=(w(y+r)-26)/4\ge0`$ sums to eight. At a nonzero frequency of multiplicity $`n`$, the transform of the weight is $`-8`$ times the column sign sum.
On the three constant-weight fibres each of the three bits is balanced, and on their sum the number $`j`$ of ones satisfies $`j\equiv3n/2\bmod2`$.
Thus $`\widehat h=-2(n-2j)`$ is divisible by eight. Extremal-coefficient inversion as in Section 4 gives $`h=(8/|K|)1_{r_0+K}`$ with $`K`$ the span of support differences.
Integrality excludes $`|K|=16`$; the positive weights are respectively 58,42,34,30 for sizes 1,2,4,8.

Here are the small residual bounds needed below. Sphere packing excludes $`[8,5,\ge3]`$. A $`[12,5,\ge5]`$ would extend to an even $`[13,5,\ge6]`$, projective by $`g(5,6)=13,\ g(4,6)=12`$.
Weight ten leaves length three for dimension four. At the remaining weights $`6,8,12`$, (1) would give $`24A_{12}=\sum_{x\ne0}(w-6)(w-8)=8\cdot13\cdot14-14\cdot16\cdot13+48\cdot31=32`$.

A lift $`c`$ of $`\gamma`$ has even residual on $`M'`$ and nontrivial pair sums at least 54. Weight 58 exceeds the length; 42 and 34 give $`[14,6,\ge6]`$ and $`[22,6,\ge10]`$.
Griesmer forces equality in the distance and residuals give the two small impossibilities. Thus the eight positive points have weight 30.
Their even residuals $`[26,6,\ge12]`$ are doubly even: weights 14,18,22 would give the two small impossibilities or length four for dimension five.
Weight 26 occurs at most $`\lfloor38/7\rfloor`$ times by the first moment, too few for a nonzero half-weight quadratic (minimum support 16).
Each of the eight words is then an $`f`$-period on $`M'`$ by the weight-sum congruence of Section 2.
Their differences give the three-space $`K`$ of periods. Its seven nonzero words have odd positive heights.
The total radical excess off zero is $`(8N-15\cdot28)/4=3,7`$ at $`N=54,56`$. The first is impossible.
In the second all seven have weight 32, giving effective length $`7\cdot32/4=56`$ on $`K`$. Every coset then averages 28, contradicting the eight weight-30 words in one coset.
This finishes 96.

## 6. The four remaining forms: shortening and the product identity

From here on **$`\delta\in\{112,120,136,144\}`$**. Thus $`q|_R=0`$ and $`q`$ is defined on $`V=M/R`$; a value-one radical vector would force 128.
Identify $`V^*`$ with $`V`$ via $`B`$ on the quotient. Let $`Z`$ be the distinct points representing columns that vanish on $`R`$. We call the points of $`Z`$ selected points, or marks. Write $`m=|Z|,\ P_s=\{z\in Z:q(z)=1\},\ k=|P_s|,\ a(y)=|\{z\in Z:B(z,y)=1\}|`$.
Use $`a_P`$ for the analogous count on $`P_s`$. When $`r=0`$, $`m=57,\ a=w`$. Write $`\chi=(-1)^q`$, with unnormalized Walsh transform using $`B`$ on a nondegenerate space.
For $`c\notin R`$ let $`\gamma=2\delta-256,\ \Lambda=m-2k-2a(c)+4a_P(c)`$. Here $`D(c)`$ denotes the sum of the products $`T(x)T(x+c)`$ over the **127 nontrivial unordered pairs** and satisfies
```math
 4D(c)=\begin{cases}112-18\tau-(\gamma/8)(3-\Lambda)&q(c)=1,\\
 98-18\tau-(\gamma/8)(3-\Lambda)&q(c)=0.\end{cases} \tag{7}
```
Indeed all 128 pairs include 64 mixed pairs by $`B(c,\cdot)\ne0`$. For $`q(c)=1`$ the trivial pair is mixed, leaving 63 mixed and $`(\delta-64)/2`$ singular-singular.
For $`q(c)=0`$ it is singular-singular, leaving 64 mixed and $`(\delta-66)/2`$ singular-singular.
Expand $`t=2T+1_{\{q=0\}}`$ in (2). On all points $`\sum T=(320-\delta)/2,\ \sum T(x)\chi(x+c)=(\gamma/8)(3-\Lambda)`$: substitute $`4T=w-27-\chi`$; only radical-annihilating columns survive the Gauss sum, and $`\sum\chi(x)\chi(x+c)=0`$.
Remove the terms at $`0,c`$ in the cross term. Every summand of $`D(c)`$ is nonnegative.

**Lemma 2 (the length-30 residual).** A full-length even $`[30,6,\ge14]`$, allowing repeated columns, has enumerator $`1+31X^{14}+31X^{16}+X^{30}`$.
Weights 18,22,26 leave the impossible lengths 12,8,4 from Section 5. Two words of weight at least 24 would be at distance at most twelve.
With an all-one word the distribution is symmetric. The number $`A_{14}+A_{30}`$ belongs to $`\{0,16,24,28,32,36,40,48\}`$ by quadratic zero counts.
Enumerate nonnegative counts with excess $`\sum(w-14)/2=39`$ and integral nonnegative MacWilliams coefficients.
In weight order $`14,16,20,24,28,30`$ the eight rows are
```math
 (48,3,12,0,0,0),(48,4,10,1,0,0),(48,5,9,0,1,0),
 (40,15,8,0,0,0),(40,16,6,1,0,0),(40,17,5,0,1,0),(32,29,1,0,1,0),(31,31,0,0,0,1).
```
In a 28-row, a weight-20 word and its partner sum in weight to at most 32, below 34. A weight-24 residual is the even-weight space on six coordinates (dimension five): its 15,15,1 pairs must be $`(14,14),(16,16),(16,20)`$, requiring $`A_{14}=30`$.
For the two remaining rows without the all-one word set $`Q=w/2\bmod2,\ P_{20}=\{w=20\}`$. Then $`w=16-2Q+4\,1_{P_{20}}-16\,1_0`$.
Outside the annihilator of the quadratic radical, $`-32m_p=4\widehat{1_{P_{20}}}(p)-16`$, so the absolute transform is at least four.
The two Parseval lower bounds are $`60\cdot16>64\cdot12`$ and $`48\cdot16>64\cdot8`$, respectively.
This proves the lemma.

For any lift $`c`$ of $`z\in P_s`$, shorten the actual column $`B(z,\cdot)`$ on $`H=z^\perp`$ (or its inverse image).
All remaining columns are active by projectivity. On $`H`$ a $`c`$-pair is mixed, its even outside weight $`b`$ satisfies $`w(c)+2b\ge54`$, so the full residual has dimension six.
Weights 34,42 were excluded in Section 5. At 30 the residual is doubly even by the same proof. At 38 the even $`[18,6,\ge8]`$ residual excludes 10 and 14 by further residuals; at most seven words of weight 18 occur by the excess 36, fewer than sixteen.
Thus at 30 or 38, $`c`$ is an $`f`$-period throughout $`H`$, including the trivial pair; call such lifts **good**.
At 26 Lemma 2 gives an all-one residual word with pair weight sum 86, hence a pair of weights 42 and 44 summing to $`c`$, covering all 56 remaining coordinates.
Call this lift **exceptional**.

## 7. Two-dimensional radical: the small values of $`m`$

For 112 and 144 averaging the four words in each fibre gives
```math
 v_y=\sum_{x+R=y}T(x)=a(y)-(m-1)/2+2q(y)\ (y\ne0),\qquad
 e=\sum_{0\ne r\in R}T(r)=(15-m)/2. \tag{8}
```
Thus $`m`$ is odd, $`1\le m\le15`$ by $`g(2,28)`$. Put $`U_0=\sum_{q=0,x\ne0}T(x)`$. A singular selected column takes value one at 16 singular quotient points, a nonsingular one at $`16+4\sigma`$ with $`\sigma=-1,+1`$ the Gauss sign.
Hence $`U_0=21+2m-4k`$ at 112 and $`25-2m+4k`$ at 144. A fibre with four good lifts makes all of $`R`$ periodic on its shortened hyperplane, by taking differences.
Then the three radical heights are odd, and $`e`$ is odd and at least three.

At $`m=3`$ the common kernel contains a space of dimension three, hence a nonzero singular $`y`$ with $`v_y<0`$.
At $`m=1`$ call the column $`p`$. The three nonzero radical frequencies have multiplicities $`n_\xi`$ divisible by four, at most 28, summing to 56.
Their distinct phases on a linear quotient section give sign sums $`s_\xi`$, and
```math
 \widehat T_y(\xi)=-s_\xi(y)/2,\qquad
 64n_\xi-n_\xi^2=\sum_{y\ne0}s_\xi(y)^2\le4\sum_{y\ne0}(p(y)+2q(y))^2. \tag{9}
```
At 144 the right side is 832 or 768, as 16 or 20 of the 36 zeros have $`p=1`$. Some $`n_\xi\ge20`$ requires at least 880.
At 112 write $`p=B(r_*,\cdot), W=\ker p`$. The number $`\eta`$ of zeros with $`p=1`$ is 12 or 16, with $`q(r_*)=1,0`$, respectively.
On $`W`$ the height sums including the origin fibre are even, hence $`f(x+y)=L_y(x)+c_y`$ on $`R`$.
Components of $`L`$ have degree at most two by (4), vanishing with $`c_y`$ at nonzero singular $`y`$.
Write $`W=(u,b)`$ with $`q=Q(u)+bq(r_*)`$ on four plus one variables. A component of $`L`$ is $`A(u)+bD(u)`$ of degrees at most two and one.
At $`\eta=12`$, $`A+QD`$ vanishes off zero and has degree at most three, hence vanishes everywhere.
A nonzero linear part of $`D`$ would give $`QD`$ a cubic term by nondegeneracy. Thus $`L=q d`$ for one fixed $`d`$.
At $`\eta=16`$ the five nonzero zeros of elliptic $`Q`$ affinely span, forcing $`D=0`$; $`A(0)=0`$ from $`b=1`$.

In both cases $`L_0=0`$; the three radical heights are odd and sum to seven. There are 55 both-odd nontrivial pairs for a radical word, giving $`T\le4`$, hence heights $`1,3,3`$ and multiplicities $`24,16,16`$.
For nonsingular $`y\in W`$ the sum is two. If $`L_y=0`$, one height is two and all three sign magnitudes are four.
Otherwise the ones form an affine half and only frequency $`L_y`$ has magnitude four. Restricted Parseval gives $`\sum_W s_\xi^2=32(n_\xi+2E_\xi)`$ where $`E_\xi`$ counts coincident phase pairs on $`W`$.
At $`\eta=12,\ d\ne0`$, a frequency different from $`d`$ would have $`n_\xi^2\ge32n_\xi`$. At $`\eta=16`$ let $`l_\xi`$ count the ten $`Q=1`$ points with $`L_u=0`$ or $`\xi`$.
Then $`n_\xi^2+32l_\xi=32(n_\xi+2E_\xi)`$, requiring at least $`6,8,8`$. At least six of the ten must have $`L_u=0`$.
A nonzero component has minimum weight four and must occupy exactly the other four; all nonzero components coincide.
This would give $`10,6,6`$. Thus $`L=0`$ on $`W`$ in either case, and on its seven-dimensional inverse image $`f`$ has support precisely $`R`$, size four below eight.

**At 144, excluding five and seven.** At seven, $`a\ge1`$ off zero, so evaluation is a single parity check of length seven. The check has size at least three by projectivity. Weight-one and weight-two evaluations require $`q=1`$. Inside the even block use a shared-coordinate pair basis, outside it singletons: basis values and intra-block polar products are all one. Only cross coefficients remain. At five the kernel has dimension at most two, all its nonzero vectors nonsingular. For an anisotropic kernel plane, any image word of weight one would have a singular lift with negative $`v`$; the image is the even five-space, and one varies the form on the perpendicular four-space. For a kernel line $`u`$ the image is full, with both lifts of each unit nonsingular, so $`B(e_i,u)=1`$; only the pairings between the five lifts vary. Retain forms with 36 zeros and tabulate $`(q,a)`$. For three frequency sizes $`n_i`$ summing to $`57-m`$, the root weights are $`57-m-n_i`$. The 71 both-odd pairs at a root word satisfy $`uv\ge u+v-1`$, giving $`240-19\tau\ge143+2U_0-\tau-71`$, and root weights at most 40.

Over all nonzero words $`\sum T^2=250-U_0`$ by (2). For each $`v`$ take the four-part partitions with entries $`0,\ldots,5`$ and the lower convex hull of $`(\sum T^2,\sum(2T+1-q)^3)`$.
Taking hull edges in increasing slope gives a rational lower bound on the third moment at the prescribed square sum.
If $`B_3\le22`$, (3) excludes nonradical $`\tau\ge8`$ (at eight, $`P-40\ge48>40`$; there are at most 40 or 39 both-odd pairs).
Hence $`T\le3`$. If $`B_3\le28`$ only weight 42 can have height four, requiring $`B_3\ge23`$. From the partitions with $`T\le3`$ bound $`\sum_i s_i^2=16\sum T^2-4v^2`$ in each fibre and compare the total with $`\sum_i(64n_i-n_i^2)`$.

`seven_columns.py --exact` gives 13 seven-column rows with $`B_3<11`$ and eight with $`B_3\le19`$ failing this energy bound.
At five, one row has $`B_3<11`$, five have $`B_3\le22`$ and fail it. In the two remaining rows $`(\#(0,4),\#(1,4);B_3^{\max},\#(v=2))=(13,7;25,31),(15,5;28,35)`$, both of image dimension four, $`n_i=16,16,20`$.
Here $`v=0,2,4`$, energy at cap three is at most 2160 versus 2416 required. A single height four improves it by at most 96, so at least three occur.
Fixing each possible count of at least five gives $`B_3<23`$ by the same hull on the other fibres.
Thus the count $`j`$ is three or four.

For the group of 20, $`|s|\le2v`$. The second row saturates $`35\cdot16+5\cdot64=880`$ off zero.
The first allows a deficit 64: $`d_y=((2v)^2-s^2)/16`$ are integers of sum four. Character sums of $`s^2`$ are multiples of 128 by phase distinctness (ordered pairs of given nonzero difference).
In each of the 65 quadratic forms of the first row the checker verifies $`400+\sum_{y\ne0}(2v)^2(-1)^{p(y)}\equiv64\bmod128`$ at every $`p`$.
Thus every half contains zero or four units of deficit; it is concentrated at one $`v=4,s=0`$ point.
Elsewhere the 20-group is saturated.

In a saturated fibre the heights lie in a single half. For $`v=2`$ the two 16-group contributions $`s^2/16`$ are both one for a single two, both zero for two ones.
At $`v=4`$ they are both 4,1,0 for partitions $`4,\ 3+1,\ 2+2`$. At the exceptional fibre a $`2+2`$ split would give unequal contributions $`4,0`$, impossible since the two total energies agree; the other splits give equal 1 or 0.
In either 16-group every $`s`$ is divisible by four, so its evaluations have even weight. Their quadratic half-parity $`q'`$ is one exactly for $`|s|=4`$.
The energy 768 gives $`|\{q'=1\}|=48-4j`$. On the kernel plane $`U`$ of evaluation $`q'=0`$, so it is affine on $`U`$-cosets.
Among the ten weight-two image points, six or five have nonsingular orthogonal representative in the two rows (the counts $`\#(q=0,a=2)`$ are 22,20; the other three nonzero kernel elements are nonsingular).
In each such coset only one point has $`v=2`$, the other three zero, forcing $`q'=0`$ on all four.
The number of single twos is therefore at most 25 or 30. The $`j`$ single fours have $`q'=0`$; the total number with $`q'=1`$ is at most $`25+7-j`$ or $`30+5-j`$, both too small.
At 144 only $`m=9,11,13,15`$ remain.

## 8. The hyperbolic cases

At 144 a radical height cannot be four since $`e\le3`$. A word of weight 44 off the radical would require $`\Lambda\ge19`$ by (7), impossible for $`m\le15`$ signs.
Hence the bound is 42 here and all nonsingular selected lifts are good.

We first record the line lower bound used in this branch. With $`n_i=\#\{x\ne0:t=i\}`$, (2) gives $`\sum\lfloor(i-1)^2/4\rfloor n_i=(476+\delta)/4`$ since $`256-\delta`$ entries are even.
Enumerate $`n_{11},\ldots,n_3`$ from this nonnegative budget, then recover $`n_1,n_2,n_0`$ by the odd count, $`\sum t(t-1)=810`$, and total number.
Impose the length-57 identities (2), necessary pair inequalities of (3), the support congruences and matrices of Section 1, and ordinary MacWilliams integrality and nonnegativity.
In particular, for each possible radical or nonradical role bound the both-odd pairs and the counts of $`(1,1),(1,2)`$, then require that the available and forced counts can fill the three radical places.
Starting at the proved $`B_3\ge11`$, there are zero,zero,one rows for 11,12,13. The row at 13 is $`(71,140,15,3,1,0,25,0,0,0,0,0)`$.
It gives $`|E_0|=4`$, so by the matrix from (4) this plane through zero is $`R`$. Its three weights 32 give effective length 48 and $`m=9`$.
All 35 nonzero singular quotient points have $`v=0,\ a=4`$ by (8). But each of the nine columns takes one on 16 or 20 of them, and $`140<144`$.
Thus $`B_3\ge14`$.

Each maximal singular three-space contains at most two selected points: its perpendicular is itself, and its inverse image has dimension five, minimum weight 28, effective length at least $`g(5,28)=55`$.
Each singular point lies on six such spaces (the hyperbolic four-space quotient has nine points on two ruling lines each); there are $`35\cdot6/7=30`$ spaces.
Hence $`m-k\le10`$. At $`m=11,13,15`$, $`e=2,1,0`$ forces $`k=0`$, impossible. At nine with $`k=0`$, the other selected points orthogonal to a selected $`z`$ occupy distinct rows of the $`3\times3`$ grid in $`z^\perp/z`$, at most three.
Thus $`a(z)\ge5`$, requiring total singular fibre excess at least nine where $`U_0-e=4`$.

At nine with $`k>0`$, all root weights are 32. For nonsingular selected $`z`$, let $`U`$ be the three-space over its line, $`H=z^\perp`$ upstairs.
The weight sum on $`U`$ gives effective length at least 54 and at most 56; at most one lift has weight 38.
Hence $`m-a(z)=3`$ or 1 and $`a(z)=6,8`$. All $`U`$-directions are periods on $`H`$; nontrivial $`U`$-cosets there have balanced $`q`$, hence at $`f=1`$ would average at least 31, exceeding $`(57+3)/2`$.
Thus $`f|_H=1_U`$; nonsingular selected points pair to one. Their Gram matrix $`I+J`$ gives $`k\le7`$.
For $`s=\sum Z`$, heights in each radical fibre in $`H`$ have common parity, so (8) gives $`s\in\langle z\rangle`$.
At $`k\ge2,\ s=0`$; at seven the seven points span and sum to zero, leaving two distinct points with zero sum.
Hence $`k\le6`$. At $`k\ge3`$, for each root word $`r\ne0`$, the difference $`D_rf`$ is the parity of half the (even) intersection with $`r`$ since $`w(r)=32`$; it is quadratic and vanishes on three distinct shortening hyperplanes.
Their common exterior is empty or has at most 32 points, below the quadratic minimum 64. Thus $`f`$ descends globally.

Outside $`H`$, $`q`$ is constant on $`U`$-cosets, ten of them singular. At $`a(z)=8`$ the only constant column on $`U`$ is $`B(z,\cdot)`$, giving mean 29 and height sum two on each of the ten.
Thus $`U_0=7+4k\ge23`$. At $`a=6`$ the other two constant columns are singular points $`t_i\perp z`$.
On each such coset the sum is $`2(B(t_1,x)+B(t_2,x))`$. For each $`t_i`$ orthogonality of characters gives eight singular quotient points with $`B(z,x)=B(t_i,x)=1`$, or four cosets.
Then $`U_0\ge3+16=19`$. Consequently $`3\le k\le6`$. Let $`h_0,g`$ count nonzero singular and nonsingular quotient fibres with $`f=1`$; $`g\ge k`$.
The singular ones have all heights one ($`a\le8,\ v\le4`$); nonsingular ones have all ones or a single three and three ones, the latter counted by $`b\le g`$.
Thus $`A_{32}=3+4h_0,A_{36}=2+2k-2h_0,A_{40}=0,A_{38}=b,A_{30}=4g-b`$; using (2) gives $`A_{34}=30-k-h_0-3g,\ 2A_{42}=14-k+h_0+g-b`$ and $`B_3=6+3k-2h_0-4g+2b\le6+k\le12`$, contradicting 14.

**Good points in nondegenerate dimension eight.** The following graph arguments apply to any set of good selected points, even in the presence of an exception. Let $`E=\{f=1\}`$. The evaluations of functionals on $`E`$ have even weight and are pairwise orthogonal (sum $`f`$ times each monomial of degree at most two). Their half-weight parity is linear, evaluation at a fixed $`h`$. For good $`z`$, $`f|_{z^\perp}`$ descends to six variables, degree at most four and hence even support there. Since $`|E|=2\bmod4`$, we have $`B(h,z)=1`$.

Join distinct good points when orthogonal. A triangle $`c_1,c_2,c_3`$ would span a three-space $`U`$ (orthogonal nonsingular points cannot have a triple relation).
On $`U^\perp`$ they are periods and $`f|_U=1`$. Its seven weights sum to at least $`3\cdot32+4\cdot30=216`$, with equality forced by the three actual vanishing columns.
Use coordinates $`u_i`$ in $`U`$, $`b_i=B(c_i,x)`$, and a remaining symplectic pair $`y`$. The mean on each fibre is $`27+|b|`$.
At $`b=0`$ periodicity and the balanced-$`q`$ mean imply $`f_0=1_{\{y=0\}}`$; at $`|b|=1`$ two periods would give at least four positive heights if $`f\ne0`$, exceeding the mean 28.
At $`b=110`$, $`\sum_u T=4`$ for each $`y`$. The second difference in $`b_1,b_2`$ has leading part $`u_1u_2`$ by (4), so the slice has quadratic part $`u_1u_2+y_1y_2`$ and period $`u_3`$.
On each $`y`$ it has weight two or six, hence two. Total eight is impossible for a doubled nondegenerate quadratic in four variables (12 or 20).

Each vertex has at most six neighbors. On $`c^\perp/\langle c\rangle`$ the form $`q+B(h,\cdot)`$ descends.
Neighbors project to distinct singular points with pairwise product one by triangle-freeness. Seven would span with zero sum by $`I+J`$, but their sum has quadratic value $`\binom72=1\bmod2`$.
Each edge sum $`s`$ belongs to $`E_0\setminus0`$ and $`h^\perp`$. At most six edges have a given sum: in $`s^\perp/s`$ their representatives have mutual product one, and a zero sum of seven is impossible since $`B(h,\cdot)=1`$ on them.
For $`l>14`$ good points choose $`B(h,t)=1`$, write $`c=t+\alpha h+y,\ y\in\langle h,t\rangle^\perp`$.
A repeated $`y`$ would give $`c,c+h`$, and the other $`l-2`$ points each meet exactly one orthogonally, exceeding twelve.
On distinct $`y`$ place $`a_y=(-1)^\alpha`$, zero elsewhere. The matrix $`K_{yy'}=(-1)^{B(y,y')}`$ has square $`64I`$; thus $`\sum_{c,d}(-1)^{B(c,d)}=a^\top Ka\ge-8l`$.
The mean degree is at least $`l/2-5`$, giving $`l\le22`$.

In either nondegenerate branch there is at most one exception. For its pair $`e,d`$ of weights 44,42, the zero sets have sizes 13,15 and meet only in its selected column.
The residual on the zeros of $`e`$ has dimension seven and distance at least four by the pair sum $`44+2b\ge52`$.
Two exceptions for the same $`e`$ would yield distinct weight-twelve words at distance two there.
Any other weight-44 word has disjoint zeros from $`e`$, giving an all-one residual at distance one from the weight-twelve word.
Thus both $`e`$ and the exceptional point are unique when an exception occurs.

At 136, weight 44 would require $`\Lambda\ge35`$ by (7), while $`\Lambda=-31-2k+4a_P\le-31+2k`$.
Thus $`k\ge33`$, incompatible with at most 22 good points and one exception. All points are now good.
The singular-side height $`U_0=2k-33`$ since a column contributes $`64+8\,1_{\{q(z)=1\}}`$ ones there.
Since $`|E_0|\ge10,\ k=21,22`$. At 21 there are more than 57 edges but at most $`6U_0=54`$. At 22 all 66 possible edge-sum places must be filled; $`E_0\subset h^\perp`$, contrary to its full rank.
This finishes 136.

## 9. The nondegenerate elliptic case

At 120 retain the vector $`h`$ representing the half-weight functional from Section 8. In this section $`N`$ and $`L`$ denote multisets on the quotient, and $`N(H),L(H)`$ denote their masses on $`H`$. Now $`k`$ is even: $`\sum_{z\in Z}zz^\top=B^{-1}`$ by the evaluation inner product, the linear terms of $`q`$ sum to zero and the four symplectic products each sum to one.
The singular and nonsingular total heights off zero are $`U_0=79-2k,\ U_1=28+2k`$. Write $`\Omega=\{q=1\},\ N=T1_\Omega,\ L=N+2\,1_{P_s}`$, a nonnegative multiset.
For $`u\ne0`$,
```math
 \hat T=-32\,1_Z+4\chi,\quad \widehat{T\chi}(u)=-4\chi(u)(w(u)+\widehat{1_{P_s}}(u)-27).
```
These follow by transforming $`4T=w-27-\chi,\ w=(57-\widehat{1_Z})/2,\ \widehat\chi=-16\chi`$. Consequently $`|L|=28+4k,\ \hat L(c)=-8L(c)`$ on $`\Omega`$. For two nonsingular nonorthogonal points
```math
 L(c^\perp\cap d^\perp)=7+k-2(L(c)+L(d)+L(c+d))\ge0. \tag{10}
```
For good $`c`$ the descended support in $`c^\perp/c`$ has at least eight points by the six-dimensional support bound of Section 1.
Each pair on that support has one nonsingular positive height. Counting the mass two at **each** nonsingular mark in the hyperplane, including any exception, gives
```math
 8+2(1+\deg c)\le L(c^\perp)=14+2k-4L(c),\quad \deg c\le k-4. \tag{11}
```
Here $`\deg c`$ includes all other selected nonsingular neighbors.

**An exceptional point.** Suppose $`c_*`$ is exceptional, with $`e,d`$ the words of weights 44 and 42 from Section 8, $`J=\langle c_*,e\rangle,\ H=c_*^\perp`$. Its three weights sum to 112, so $`J`$ is active on all 56 shortened coordinates. Each nontrivial $`J`$-coset in $`H`$ averages 28 with two words of each parity and total height one. In $`J`$ only zero has $`f=1`$. Hence $`|E\cap H|=32`$ and the half-weight functional represented by $`h`$ in Section 8 gives $`B(h,c_*)=1`$. Let $`d_0`$ count the other nonsingular selected points in $`H`$; all are good and have $`B(e,v)=1`$ by the unique common zero of $`d,e`$. Let $`s`$ count nontrivial cosets with the height one at a nonsingular word. Then $`N(H)=4+s`$, and $`L(c_*)=2`$ yields $`s=2(k-d_0)`$.

In the 56 coordinates the three groups on $`J`$ with labels $`01,10,11`$ have sizes 30,12,14. On a nonzero quotient fibre $`y`$ write $`r_y`$ for the height-one position, $`\eta_y=(1,B(e,y))`$.
Its sign sum in group $`i`$ is $`-2((-1)^{i(r_y)}+\chi(y)1_{i=\eta_y})`$, by transforming $`w=27+\chi+4T`$.
If $`i=\eta_y`$ the square is 16 exactly at a singular height-one lift, zero otherwise; if unequal it is four.
Restricted Parseval, allowing repeated phases, requires $`12^2+16\cdot4+16j_{10}\ge32\cdot12,\ 14^2+15\cdot4+16j_{11}\ge32\cdot14`$, hence $`31-s=j_{10}+j_{11}\ge23`$.

On $`X=H/\langle c_*\rangle`$ let $`g(x)=f(x)+f(x+c_*)\bmod2`$; $`g(0)=1,\ D_e g=1`$. Its quadratic part has rank two.
Indeed in Lemma 2 the length-30 residual has all-one direction $`e`$; its column multiplicities on an affine five-space have nontrivial transforms $`\pm2`$, so their squares sum to 32 by Parseval.
There is one double and three missing points. Translate the double to zero: the missing points are the three nonzeros of a plane, since independent ones admit a character giving correction four.
The Fourier correction is $`-2`$ on the plane's annihilator off zero, $`+2`$ elsewhere. Now $`g=(b-14)/2\bmod2`$ for residual weight $`b`$, so on a five-variable section it is the indicator of a codimension-two subspace up to complement and linear terms.
The value at zero agrees; the sixth direction switches the value. This proves the rank assertion.
For a good neighbor $`v`$, $`D_vg=0`$ on $`v^\perp`$. Its polar functional is zero or $`B(v,\cdot)`$, and the latter is excluded by evaluation at $`e`$.
On its four-dimensional polar radical the conditions $`g(v)=g(0),B(e,v)=1`$ are independent if solutions exist (the first linear part takes one at $`e`$, the second zero).
Distinct neighbors have distinct images since $`v+c_*`$ is singular. Thus $`d_0\le4,\ k\le8`$.

**Two graph arguments used with and without the exception.** At $`k=2`$ (11) fails. At four there are at least three good points, each of mass at least three: (10) forbids a nonorthogonal pair, and Section 8 forbids an orthogonal triple.

At six all good masses are three by (11), each hyperplane has mass fourteen. For a nonorthogonal good pair, (10) gives $`1-2L(c+d)`$, hence a unique unit of mass there and $`L(c+d)=0`$. Common good neighbors are impossible; triangle-freeness gives maximum good degree one.

On $`c^\perp/c`$ evaluation $`j(v)=(B(v,s))_{s\in S}`$ on the descended support is an isometry by its second moment matrix. For $`B(c,d)=1`$, $`q(x)+B(d,x)`$ descends and on $`S`$ it is a unit vector: use the representatives in $`d^\perp`$, where all nonsingular positive mass is that unique unit (it has $`T=1`$). Distinct $`d`$ give distinct units by injectivity and $`L(c+d)=0`$. For three such $`d,e,t`$, the dot product of the differences of units gives $`B(d+e,d+t)=1`$. Thus the number of orthogonal edges among them is even, hence zero by degree one. An orthogonal edge would have an outside good point nonorthogonal to both ends and to a third good point, impossible, since there are at least five good points.

Five hyperplanes now have union mass at least $`5\cdot14-\binom52=60>52`$.

Four mutually nonorthogonal good points span a nondegenerate four-space $`U`$, identifiable with the even five-space with these points $`e_i+e_5`$, $`q_U=|\cdot|/2\bmod2`$, by matching basis values and products.
Its complement $`W`$ is hyperbolic. Translation $`F(x)=f(x+h)`$ is invariant under $`t_c(x)=x+B(c,x)c`$ at every good point by its local period.
The four transvections act by the transpositions $`(i,5)`$; at each $`w`$ the function depends on the $`U`$-weight $`0,2,4`$ alone.
Its sum on $`U+w`$ is odd by (4), so the values at 0 and 4 differ (class sizes 1,10,5). No invariant direction $`u+w,\ |u|=2,\ w\ne0`$ is possible: take $`t\in W`$ pairing to one with $`w`$; at $`u+t`$ and $`u'+t`$ with $`u'`$ a disjoint two-set the images have weights 0 and 4 on the same slice.
Thus mixed good directions have weight-four $`u`$ and nonsingular $`w`$. Conjugation permutes all five positions of the missing bit.
Distinct such $`w,w'`$ cannot be orthogonal: choosing different missing positions, $`t_ct_dt_c=t_{c+d}`$ would give a forbidden mixed weight-two direction.
Write $`W=A\perp A'`$ as two anisotropic planes. Its nonsingular points are their six nonzero points, so all mixed $`w`$'s belong to one plane $`A`$.
All good points lie in the union of a hyperbolic six-space $`U\perp A`$ and $`A'`$. At most two lie in $`A'`$ by $`B(h,c)=1`$.

For an exception at $`k=8`$, $`d_0=4`$. The four good neighbors project onto an entire affine plane; their sum is zero or $`c_*`$, and pairing with $`h`$ excludes $`c_*`$.
Their nonorthogonality graph has even degrees and even edge count by $`q`$, and no independent triple; it is a four-cycle.
Each other good point is orthogonal to an even number of the four. Two orthogonal neighbors would either make a good triangle or contradict (10): at a nonorthogonal pair the upper bound is three but $`c_*`$ and the outside good point contribute five.
Thus the other three meet all four nonorthogonally. Two of the three are nonorthogonal, giving four mutually nonorthogonal good points with an edge of the cycle.
Apply the transposition argument above: no good point can lie in $`A'`$ because it would have degree at least five against (11).
In the hyperbolic six-space use the even eight-space modulo ones, with half-weight parity (36 zeros).
Nonsingular points are the unique weight-two representatives, or edges on eight vertices. The condition $`B(h,c)=1`$ selects a bipartite cut.
Zero sum of the four good neighbors means their four edges have no odd vertices, or eight; eight would be a matching, giving an orthogonal triple.
Thus they form a four-cycle. No new edge of the cut meets all its edges (only a diagonal could).
This contradiction eliminates the exception.

**The all-good case, $`k\ge8`$.** The graph is triangle-free and by (10) a nonorthogonal pair has at most $`(k-5)/3`$ common neighbors. There are four mutually nonorthogonal points. Otherwise every neighborhood is independent of size at most three. At $`k\ge10`$ delete a vertex and its neighbors; six vertices in a triangle-free graph contain an independent triple, to which the deleted vertex can be added. At eight there are no four-cycles by the common-neighbor bound. A vertex of degree at most one works as before; a cubic graph of girth at least five would need ten vertices. Delete a degree-two vertex and its two neighbors. The five remaining vertices contain an independent triple or form a pentagon (both graph and complement then have maximum degree two). Each deleted neighbor meets at most one pentagon vertex by girth. Two nonadjacent remaining vertices avoiding both, together with those two neighbors, give four.

Use the transposition argument: a selected point in $`A'`$ would have degree at least $`k-2>k-4`$.
In the eight-vertex model all edges cross an even cut of type $`2+6`$ or $`4+4`$. No three disjoint edges exist.
Bipartite matching/cover duality gives a two-vertex cover. Opposite-side stars have at most seven edges in total.
On the same side let the sizes be $`r,s`$, both at least two since each is at most six. Two edges of either star are nonorthogonal and are both orthogonal to at least the other star's size minus two.
Thus $`3(s-2),3(r-2)\le k-5`$; addition gives $`k\le2`$. This finishes every positive $`k`$ without an upper weight assumption stronger than 44.

**The all-singular column case $`k=0`$.** The multiset $`N=L`$ has size 28 and gives an auxiliary evaluation of weight $`b(u)=(28-\widehat N(u))/2`$. From the transforms above,
```math
 b(u)=40-w(u)+8\,1_Z(u)\quad(q=0,\ u\ne0),\qquad b(u)=w(u)-12\quad(q=1). \tag{12}
```
Its binary second moment is $`B^{-1}`$ since $`N\bmod2=1_{E_1}`$; the evaluation is injective and its inner product is $`B`$.
Equation (10) gives $`T\le3`$ on $`\Omega`$; a point with $`T=3`$ would have no mass nonorthogonal to it, contradicting $`b=26`$.
The double points ($`T=2`$) are mutually orthogonal. On every maximal totally isotropic four-space $`S`$, $`(1_Z+N)(S)=5`$: $`q|_S`$ is nonzero linear, and the coset inducing the same functional is entirely nonsingular by the elliptic Gauss sum, hence contains no column.
Every column outside $`S`$ takes one on four of its eight nonsingular points, giving $`N(S)=[4(57-|Z\cap S|)-8\cdot26]/4`$.
Thus at most two doubles exist. A double $`c`$ has $`b(c)=22`$; the six entries of the auxiliary multiset $`N`$ on $`c^\perp`$, counted with multiplicity, sum to $`c`$, by total vector sum zero and second moment $`B^{-1}`$.
A second double there would leave two nonsingular points in $`c^\perp`$ summing to $`c`$, impossible.
Write $`j=A_{34}\le1,\ d=A_{40},e=A_{44}`$. By the **length-57 first and second moments (2)**, the successive counts from 26 to 44 are
```math
 (108+j,75-j-d-3e,28-2j,9+2j+3d+8e,j,35-j-3d-6e,0,d,0,e). \tag{13}
```
The weight-40 and weight-44 points are in $`Z`$ by (12). If $`n_i`$ count selected points of weight $`i`$, then $`n_{28}+n_{32}+n_{36}+d+e=57`$ and the auxiliary second moment $`64(28\cdot29+2j)`$ gives $`n_{32}+2n_{36}=75-2j-3d-4e`$.
For $`H=T1_{\{q=0\}}+7\,1_0\ge0`$ the transform has value 79 at zero and $`7+\chi(56-2w)-16\,1_Z`$ elsewhere.
Nonnegative triple convolution gives
```math
 0\le\sum\hat H^3/1536=-12+16j-2d-8e+2(n_{32}-A_{32}).
```
At $`e\ge1`$ the right side is at most $`-4`$; hence $`e=0`$.

We now apply the **two-block distribution and row elimination** to (13) with $`e=0`$. Exhaust nonnegative $`n_{28},n_{32},n_{36},n_{40}`$ with sum 57 and $`n_{40}=d`$.
Formula (12) gives every type $`(w,b)`$; impose the first two moments of $`b`$, and nonnegative integer dual coefficients on blocks 57,28.
There are 23,22 tables for $`j=0,1`$; $`\sum\hat H^3\ge0`$ rejects 23,18 of them. Each of the four remaining tables has a unique word $`c`$ of type $`(34,22)`$.
Pair the other 254 words; unknowns count unordered pairs of types. In each block require feasible inside and outside weights $`(i+j-w(c))/2`$ for the outside weight, with the block's own $`w(c)`$.
Fix the margins. With $`A=57-2w,\ D'=28-2b`$, the transform pairs are
```math
 (1_Z,A),(N,D'),(A,256\,1_Z),(D',256N),(\chi,-16\chi),(\chi A,-16\chi A),(\chi D',16\chi D').
```
The last two follow from the quadratic Gauss sum on translates by singular and nonsingular columns. For each pair of these functions use
$`256\sum_xF(x)G(x+c)=\sum_x\widehat F(x)\widehat G(x)(-1)^{q(c)+q(x)+q(x+c)}`$.
The trivial pair is known. On all four systems integer elimination gives a row with coefficients of one sign and right side of the opposite sign (`checks4/elliptic_zero.py`). Hence 120 is impossible.

## 10. The elliptic six-space: roots, five columns and scalar budgets

It remains to exclude $`\delta=112`$. An exception inside a marked nonsingular fibre gives a plane $`J`$ of weights 26,42,44 in the shortened hyperplane.
As above every nontrivial $`J`$-coset has total height one, hence weights at most 32. Its 42 and 44 are unique and determine the exceptional lift.
The other three lifts in its radical coset would all be good periods on the same hyperplane. Their differences span $`R`$, making $`f`$ constant on a coset on which its values are zero and one.
Thus every marked nonsingular fibre is good.

Consequently $`k>0`$ requires $`m=5,9`$ by (8) and the odd root heights. At five the root weights are 32,32,40, at nine all 32.
The three-space $`U`$ over a marked nonsingular line and its shortening hyperplane $`H`$ satisfy $`f|_H=1_U`$ by the averaging argument of Section 8.
Its effective length is at least 56 at five and at least 54 at nine. Thus $`a(z)=4`$ at five (all four weights 30), and 6 or 8 at nine.
Distinct nonsingular marks pair to one. For each such mark $`z`$, $`s=\sum Z\in\langle z\rangle`$ by fibre parity. At five the six singular outside $`U`$-cosets have sum two each, so $`31-4k\ge5+12,\ k\le3`$.

**Five columns of rank four.** The common kernel has dimension at most two by $`v\ge0`$. If $`k>0`$ five independent columns are impossible by $`s\in\langle z\rangle`$. At rank four the kernel is anisotropic, and a weight-one image would have a singular lift with negative $`v`$. The image is the even five-space and the five points span a nondegenerate four-space, with sole relation their sum. Join pairs of product one. Degrees are even, none zero. With a degree-four point the possibilities are one center and two peripheral edges (six edges), or the complete graph (ten): two centers alone force identical peripheral adjacency rows and deficient rank. At $`k>0`$ there is such a center, $`k`$ is even since $`q(s)=0`$, hence $`k=2`$. Both nonsingular marks have degree four, so the graph is complete. Each radical difference $`D_rf`$ has degree at most two by (4) and is zero on the two corresponding shortening hyperplanes; it is a multiple of their defining product. The weight-two evaluation on those two positions has a singular lift (anisotropic kernel plane), hence $`v=0`$ there; the multiple vanishes. The descended support has at least eight points by Section 1. Nonzero singular fibres have $`v\le2`$; if $`g`$ nonsingular support fibres occur, $`g\ge7`$ and there all heights equal one. Using $`U_0=23,\ \sum_{x\ne0}T=111,\sum_{x\ne0}T^2=258-U_0`$ gives $`A_{32},A_{36},A_{40},A_{44}=2,9,1,0`$ and $`A_{30}=4g,A_{38}=0,A_{42}=(g+3)/2`$. The cubic moment gives $`B_3=46-4g\le18`$. A nonradical 42 has 24 both-odd pairs, so (3) gives $`88-24\le-136+8B_3`$, or $`B_3\ge25`$.

At $`k=0`$, a radical word has $`240-19\tau\ge111+2U_0-\tau-55`$ from its 55 both-odd pairs and $`uv\ge u+v-1`$.
At five $`U_0=31`$, giving radical heights $`1,2,2`$, frequency sizes $`20,16,16`$. At rank four a five-cycle has odd edge count, impossible by $`q(s)=0`$; the complete graph has elliptic span (six zeros of $`\binom{|x|}2\bmod2`$ in four variables), whereas the complement of the anisotropic plane is hyperbolic.
The one-center graph therefore gives
$`Z=\{e_1,e_2,e_3,e_4,e_1+e_2+e_3+e_4\}`$, $`q=x_1x_2+x_3x_4+x_5x_6+x_5+x_6`$.
Here $`v=0,2,4`$ occurs 17,39,7 times off zero. The radical parity on each fibre is affine, with linear part $`L_y`$ of degree at most two in $`y`$, vanishing on the 17 zero fibres; $`L_0=d`$ is the 20-frequency.
For a group of size $`n`$, define $`b_\xi=1_{\{L_y\notin\{0,\xi\}\}}`$, a scalar quadratic. If it is one, the two halves at $`\xi`$ each have an odd entry.
Hence the square-sum loss below $`4v^2`$ in units of 16 is at least $`b_\xi,3b_\xi`$ at $`v=2,4`$.
The total budget at $`n=20,16`$ is $`(1072-64n+n^2)/16=12,19`$. Of 32 quadratics after zero constraints, the first budget with constant zero allows only zero; the second with constant one allows six, each supported on the origin and fifteen points with $`v=2`$.
Thus $`L_y=0,d`$. On the seven $`v=4`$ fibres the required counts of maximal magnitude eight are $`4,6,6`$ by (9).
Partitions $`4,2+2,1+1+1+1`$ contribute on $`3,1,0`$ frequencies. At least five single fours are needed for sixteen contributions, but each contributes to the group requiring only four.

**The pentagon.** At rank five the kernel is a nonsingular line $`u`$. The two lifts of each unit are nonsingular, so $`u=\sum Z=s`$. This is the radical of the span of $`Z`$. Degrees are even, none zero and the edge count is odd since $`q(s)=1`$; the degree-four cases just described give even edge count or deficient rank. Hence the graph is a pentagon. Extend its basis by a sixth point pairing to one only with the first. Elliptic type fixes its value at one, giving $`q=\sum_{i\bmod5}x_ix_{i+1}+x_0x_5+x_5`$. For $`v=0,1,2,3,4`$ the counts are $`11,20,15,12,5`$. All five fours have $`q=1,a=4`$. Weight 42 would require $`v=4`$, but (7) there requires $`-32\ge-24`$.

For a radical frequency $`\xi`$ let $`j`$ be the height sum on its one-half and $`\ell_\xi=j(v-j)=(4v^2-s_\xi^2)/16`$. Parseval for $`n`$ distinct phases gives the exact budget
```math
 R(n)=\sum_{y\ne0}\ell_\xi(y)=\bigl(4\sum_{y\ne0}v_y^2-64n+n^2\bigr)/16. \tag{14}
```
Here the budgets are 12,19,19. On $`s^\perp`$ the heights sum to an even number and the scalar quadratic $`b_\xi`$ above gives baseline $`b_\xi,3b_\xi`$ at $`v=2,4`$, zero elsewhere.
Excess above it is zero at two and zero or four at four. At $`v=1,3`$ the loss is zero, or zero/two respectively.
Let $`Y_\xi`$ sum the $`v=3`$ points with loss two. The transform of $`s_\xi^2`$ is always a multiple of 128 by distinct phases and paired differences.
Thus on each half $`B(z,y)=1`$, $`\sum\ell_\xi\equiv\sum v_y^2/4\bmod4`$, determining $`B(z,Y_\xi)`$ from the baseline.
Eliminating scalar coefficients on known zeros leaves 32 forms. The third entry is 1 if the congruences force $`Y_\xi=0`$ and 0 if they force $`Y_\xi\ne0`$. In order of group size, baseline, this indicator, number of $`v=4`$ points with zero bit, and count, the rows are
```math
 (20,0,0,5,1),(20,12,0,3,5),(16,11,0,3,5),(16,15,1,3,5),(16,15,1,5,1),(16,19,0,1,5).
```
In every row $`Y_\xi\perp s`$. An exhausted budget requires $`Y_\xi=0`$; the group 20 must have zero form, so the other two forms coincide (the three bits sum to zero).
Their common baseline is 11 or 15. Measured in units of two the remaining budgets total 14 or 10.
At least three $`v=4`$ fibres have all bits zero. Without 42 they split $`2+2`$ or into four ones, costing at least four units each.
This exceeds ten; at baseline 11 all three $`Y_\xi`$ are nonzero and perpendicular to $`s`$, while every $`v=3`$ point pairs to one with $`s`$.
At least two such points per group add six more units, exceeding fourteen. The scalar computations are `checks4/five_derivative.py` and `checks4/pentagon.py`.
This eliminates five.

**Seven columns.** Here $`k=0,\ U_0=35`$; the root inequality gives heights $`0,2,2`$ or $`1,1,2`$, frequency sizes $`22,14,14`$ or $`18,18,14`$. No 44 exists: a nonradical one needs $`\Lambda\le-13`$ by (7), and the roots are too small. The evaluation is injective and has a unique check of weight $`3\le l\le7`$. On its even block $`A`$, $`q`$ is half-weight (all two-sets nonsingular); on the remaining free block $`X`$ it is $`j+\binom j2`$ at weight $`j`$. At seven the sign sum is $`+8`$, wrong type. At six the point of the free column must be the all-one radical of $`A`$, which is nonsingular. At three $`X`$ is elliptic nondegenerate of dimension four, and its hyperbolic plane complement cannot supply three distinct singular points.

At $`l=5`$, $`A^\perp`$ is a hyperbolic plane with free columns $`z_6,z_7`$. Free units have forms $`u_6+z_7,u_7+z_6`$ for weight-two $`u_j\in A`$.
If $`v_i`$ misses only coordinate $`i`$, the marked columns in the check block are $`v_i+(u_6)_iz_6+(u_7)_iz_7`$; their singularity makes the two supports disjoint.
Choose them $`12,34`$. The five evaluation-weight-six points have quadratic values $`1+(u_6)_i+(u_7)_i`$; weight seven is impossible.
At $`l=4`$ write $`v,u`$ for the all-one vectors of $`A,X`$. They are singular radical directions of their respective restrictions.
In $`X^\perp/u`$ the four marked check points force a hyperbolic plane and consist of the two pairs $`a,a+u,b,b+u`$ (including $`u`$ would give a triple relation).
Thus $`B(v,u)=0`$; the weight-seven point $`u+v`$ is singular. The three weight-six points have values $`1+B(v,x_j)`$ for free units $`x_j`$; exactly two coefficients of $`v`$ in the free column basis are one.
For the explicit model write the free columns $`d,d+v,e'`$; $`B(a,b)=B(d,e')=1`$. Also $`B(u,d)=B(u,e')=B(v,a)=B(v,b)=1`$.
Shifting $`a,b`$ by $`u`$ and $`d`$ by $`v`$ sets $`B(a,e')=B(b,e')=B(a,d)=0`$. In the anisotropic plane $`\langle u,v\rangle^\perp/\langle u,v\rangle`$, $`a+b,d+e'`$ are independent, forcing $`B(b,d)=1`$; the remaining products vanish.
In either model the unique nonsingular $`a\ge6`$ point has $`v=5`$. Only it can contain 42 by (7), at most once (partition $`4+1`$); equality in (7) then forces a root of height zero.

Set $`K=s^\perp`$. The even-$`v`$ side is the affine complement and the odd side is $`K`$. The off-zero counts at $`v=0,\ldots,5`$ are **$`l=4:\ (12,18,16,12,4,1)`$** and **$`l=5:\ (10,22,16,8,6,1)`$**.
By (14), $`R(14),R(18),R(22)=26,18,12`$. The half-sum parity $`j_y\bmod2`$ is quadratic: it is a radical difference of $`f`$ on a translated linear section and (4) has no radical direction.
Its restriction to the even side vanishes at zero heights; on the odd side the quadratic part is the same and the constant is $`(n-6)/4\bmod2`$.
A change of section swaps halves, permitting cancellation of any linear term there without changing parity on the even side.
This normalization may be made separately for each scalar bound.

For each character $`\chi_p(y)=(-1)^{p(y)}`$ on $`K`$, $`X_p=n+\sum_{y\in K\setminus0}\chi_p(y)(4j_y-2v_y)`$ is between zero and 64: it counts 32 times the number of phases above $`p`$, at most two.
On all of $`V`$ the same bound holds with 64 times a zero-or-one multiplicity. For any rational $`h_p`$, a lower bound for the cost on the chosen domain off zero is
```math
 \sum_p(nh_p-64\max(h_p,0))+
 \sum_{y\ne0}\min_{j\ \mathrm{allowed}}\{j(v_y-j)+(4j-2v_y)\sum_ph_p\chi_p(y)\}. \tag{15}
```
Add $`\sum_p(h_pX_p-64\max(h_p,0))\le0`$ to the actual cost, then minimize independently. Here $`0\le j\le v_y`$ with the prescribed parity.
On the even side charge $`b_\xi,3b_\xi`$ at 2,4. Its three scalar bits sum to zero. If all are zero at four, no single height four is possible there, so add at least eight to the joint cost.
For $`l=4,5`$ respectively the zero restrictions leave 16,64 quadratics; surviving scalar counts for sizes 14,18,22 are $`3,1,0`$ and $`14,8,0`$. For both relation lengths, no scalar quadratic survives at group size 22, which excludes the profile $`(22,14,14)`$.
The $`18,18,14`$ groups admit 1,28 ordered zero-sum triples, with minimum costs 94,90 versus 62.
This proves the seven case by (15) (`checks5/seven_scalar.py`).

## 11. Nine columns with nonsingular marks

At $`m=9,\ k>0`$ all roots have weight 32. As in Section 8, $`1\le k\le6`$, and $`k\ge3`$ implies $`s=0`$ and descent of $`f`$.
For $`m\ge9`$, $`e\le3`$ precludes radical weight 44. A nonradical 44 needs $`\Lambda\le-13`$ by (7), impossible for nine signs (also for eleven).
We keep $`d=A_{44}`$ in the following moment formulas to make their scope explicit.

Let $`F`$ be the descended support for $`k\ge3`$, $`g`$ its nonsingular count. It is even of size at least eight, vector sum zero, and $`g`$ is odd (the full coefficient of $`qf`$ counts the three choices of two out of three symplectic pairs).
Apart from zero and the $`k`$ marked nonsingular points, all support points pair to one with all $`k`$ by $`f|_H=1_U`$.
A dependence among the marks would be their full odd sum by $`I+J`$, making the conditions inconsistent and the support too small.
Otherwise the common affine space has size $`2^{6-k}`$; at $`k=4,5,6`$ this forces size eight. At three their sum $`r\ne0`$ is singular and the affine space splits into pairs $`y,y+r`$ interchanging $`q`$.
The support in this space has sum $`r`$, so cannot use all eight. If it uses six, the omitted two sum to $`r`$, leaving three nonsingular, contrary to odd $`g=3+3`$.
Again $`|F|=8`$.

Evaluation on the seven nonzero points gives an isometry with the even seven-space by its second moment.
The projection $`I+J`$ identifies a frame of pairwise product one. Half-weight parity $`q_b`$ on the even seven-space has sign sum $`+8`$; the original elliptic form is $`q_b+B(u,\cdot)`$ with $`q_b(u)=1`$.
All frame points have evaluation weight six. The number of singular frame points is the evaluation weight of $`u`$, two modulo four; at least three frame points are nonsingular, so the frame has two singular and five nonsingular points.
At the two singular ones $`a=8`$; at the others $`a=6,8`$, the latter counted by $`b=A_{38}`$. Their total evaluation weight is $`46+2b`$.
Only frame columns can contribute six, at most $`k+2`$ of them, others at most four. Thus $`b\le k-3`$.
Here $`A_{32}=11,A_{40}=0,A_{30}=20-b,U_0=39-4k`$. The moments give
$`A_{36}=14-2k-2d,\ A_{34}=19+k+2d,\ 2A_{42}=k+7-b-2d,\ B_3=34-3k+2b-4d`$.
With $`d=0`$, 42 occurs, so $`B_3\ge25`$ as in Section 10. This leaves $`k=3,b=0,B_3=25`$. At a 42-word equality in (3) requires 24 pairs $`(1,1)`$ and 32 pairs $`(1,2)`$, but only 20 words have $`t=2`$.

At $`k=2`$ the marks $`z_1,z_2`$ span an anisotropic plane $`P_0`$, with hyperbolic complement $`W`$; $`s=0`$.
Let $`u=z_1+z_2`$. Among the seven singular marks let $`b_0,b_1,b_2,c`$ count plane components $`0,z_1,z_2,u`$.
Then $`c\le6`$; $`a(z_i)\ge6`$ yields $`b_i+c\ge5,\ c\ge3+b_0`$. Sum $`a`$ over the six singular $`u+w,\ q_W(w)=1`$.
On the six $`w`$'s, singular/nonzero and nonsingular $`W`$-columns contribute four/two before a possible flip.
The sum of $`a`$ is $`40-2c`$, so their even $`v`$'s sum to $`16-2c\le10`$. One is zero, and a radical difference vanishing on both shortening hyperplanes is a multiple of $`B(z_1,x)B(z_2,x)`$; the zero fibre makes it vanish.
Thus $`f`$ descends. On three $`W`$-slices it is $`1_0(w)`$. The plane second difference has polar part $`B_W`$ by (4), so the fourth slice $`u+W`$ is $`1_0+q_W+B(v_*,w)+d'`$.
Let $`F`$ be the descended support in all of $`V`$, $`h`$ its nonzero singular count and $`g`$ its nonsingular count (including both marks). Singular support points require height sum at least four, hence $`4h\le16-2c\le10`$. Counting the linear form on six nonsingular and ten singular $`w`$'s yields $`(h,g)=(0,11),(2,7),(2,5)`$ for $`(v_*,d')=(0,1),(\text{nonzero singular},0),(\text{nonsingular},1)`$.

Here $`s=0`$ makes $`a`$ even and at most eight. A support fibre has four odd positive heights, so (8) forces $`a=8,v=4`$ at a singular support point and $`a=6,8,\ v=4,6`$ at a nonsingular one.
In the latter the value eight counts exactly $`b=A_{38}`$. Thus $`\sum_F a=8h+6g+2b`$, independently of the argument for $`k\ge3`$.
At $`(2,5)`$ the frame of seven would give at most $`6\cdot4+4\cdot5=44<46`$. At $`(2,7)`$ the seven on the fourth slice are the translate of the six nonsingular points by $`v_*`$, together with zero.
Their nontrivial sign sums are $`1-2(-1)^{q_W(t)+B(t,v_*)}`$. The two marked nonsingular columns contribute eight each, the other seven at most six each including the two marked support points, giving $`\sum_Fa\le58,\ b=0`$.
At $`(0,11)`$ the nine are the nonzero singular points of $`W`$, giving $`66+2b=48+4c\le72,\ b\le3`$.
Substitute $`A_{32}=3+4h,A_{36}=14-2h,A_{40}=A_{44}=0,A_{30}=4g-b,A_{38}=b,U_0=31`$ into (2). At $`(2,7)`$, $`2A_{42}=11-b`$ is odd.
At $`(0,11)`$, $`2A_{42}=13-b>0,\ B_3=8+2b\le14`$, contradicting 25.

At $`k=1`$ let the marked point be $`z`$, $`s\in\langle z\rangle`$ because $`f`$ is radical-constant on every fibre in $`H=z^\perp`$.
Choose a nonsingular partner $`d`$ with $`B(z,d)=1`$, giving an anisotropic plane and its hyperbolic complement $`W`$; put $`U=R+\langle z\rangle`$ upstairs.
If $`a(z)=8`$, the other marks project to a multiset $`M_8`$ on the six nonsingular $`W`$-points, with at most double multiplicities.
The nontrivial $`U`$-cosets in $`H`$ average 28 and have a single height two. Transforming on the character of $`U`$ killing $`R`$ but not $`z`$ gives $`|\widehat M_8(y)+2(-1)^{q_W(y)}|=2`$ off zero, ten at zero.
With $`b'`$ doubles, summing squares gives $`160=16(8+2b')-4\cdot4\cdot8+64=64+32b'`$. Three doubles leave two distinct singles, with nonzero projected sum, contradicting $`s\in\langle z\rangle`$.
Thus $`a(z)=6`$.

The three columns killing $`U`$ are $`z`$ and $`w_i+q_W(w_i)z,\ i=1,2`$, distinct nonzero $`w_i\in W`$.
Use $`p=0,1`$ inside/outside $`H`$, $`t_i=B(w_i,y)+p q_W(w_i)\bmod2`$ and the integer $`t'=t_1+t_2`$.
The fibre mean is $`27+p+t'`$. All seven nonzero heights in $`U`$ are one. In $`H\setminus U`$ the eight heights are even of sum $`2t'`$; outside they sum to $`V'=2t'+4q,\ q=1+q_W(y)\bmod2`$.
The six nonsingular points $`\Omega_W`$ are two anisotropic triples; their pair differences exhaust the 15 nonzero vectors.
On the outside, $`t_i=0`$ at the two points of $`\Omega_W`$ with difference $`w_i`$. The pairs share one endpoint or are disjoint.
The six points have only their full affine relation, so every permutation extends affinely. It preserves their set and therefore $`q_W`$ (and its complement); it carries the two affine functions with it because their restrictions there determine them.
The following counts use $`q_W,t_i`$ and degrees of polynomials, without using the polar pairing after this normalization.

The six outside singular fibres have total height 16; $`H`$ has singular total $`35-16=19`$, three from the roots and the rest from eight twos.
The nonsingular total on $`H\setminus U`$ is also 16. At the 15 nonzero $`W`$-indices in $`H`$, $`t'=0,1,2`$ has frequencies 3,8,4.
With $`e_H=A_{42}(H)\le4`$, the nonzero counts in $`H`$ from 26 to 42 are $`(52+e_H,52,4,3,8-2e_H,8,0,0,e_H)`$.
Divide each outside fibre into two radical halves. If a word in one half of sum $`u`$ has height $`i`$, (7) gives $`D(c)=20+4q+2u-9i`$, at least $`V'-i`$ just from its pairs with $`U\setminus0`$.
Hence
```math
 i\le\lfloor(20+4q+2u-V')/8\rfloor. \tag{16}
```
The two half sums differ by $`\Delta=|2u-V'|`$, the sign magnitude from the six columns of the above character.
Their projected multiset $`M_6\subset\Omega_W`$ has $`d_2`$ doubles. In $`H`$, $`\widehat M_6+2(-1)^{q_W}`$ has value eight at zero, and values $`0,\ \pm2,\ 0\text{ or }\pm4`$ at $`t'=0,1,2`$.
The listed values have squared sum $`64+32+16j`$, where $`j`$ counts the cases of magnitude four. Parseval gives $`\sum_y\widehat M_6(y)^2=16(6+2d_2)`$. Since $`q_W`$ is hyperbolic and all six projected columns are nonsingular, $`\sum_y\widehat M_6(y)(-1)^{q_W(y)}=6(-4)=-24`$. Expanding the same squared sum gives $`16(6+2d_2)-4\cdot24+64=64+32d_2`$. Three doubles contradict the necessary component sum $`w_1+w_2`$; hence $`d_2=1,2`$.
Outside, double phases cancel. For $`s=\alpha z`$ both half sums have parity $`\alpha`$. Hence $`\Delta=2`$ when $`V'/2+\alpha`$ is odd, else zero or four; four requires $`d_2=1`$ and occurs exactly twice since its four singles are affinely independent.
Formula (16) excludes an outside 42.

In coordinates $`b,r_1,r_2`$ on $`U`$ with $`b`$ along $`z`$, polarization and the known $`p=0`$ slice give
```math
 f=1_{\{y=0\}}+p(bq_W(y)+G_2(y,b,r)),\qquad \deg G_2\le2. \tag{17}
```
The polar rank in the three fibre variables is constant on $`p=1`$. At rank zero $`\alpha=0`$; the three linear coefficients are two affine functions and $`q_W+`$affine.
They vanish when $`V'<4`$; otherwise any nonzero coefficient requires four odd heights, and all-zero coefficients permit zero or eight.
At rank two the radical vector has $`b`$-component $`\alpha`$, the $`r_1r_2`$ coefficient by the parity of a four-point half.
Its difference is $`\alpha q_W+`$affine, giving four odd heights when one and two or six otherwise.
Rank two cannot occur if $`V'=0`$ occurs. If $`\alpha=0`$ and that difference is identically zero, the radical vector is a global period.
Its nontrivial height-pair product sum is $`(183-55-2(35-1))/4=15`$, so $`|\{f=1\}|\le32`$.

`checks5/nine_one.py` aggregates these affine coefficient conditions without choosing positions of odd heights.
Take unordered four-part partitions in each half subject to (16), retaining counts of odd heights on each quadratic level, weights 38,40,42, the square sum, and the number of fours in $`\Delta`$.
Impose $`\sum T^2=223,\ U_0=35,\ U_1=76`$, the known $`H`$ counts, (2), $`B_3\ge11`$ (25 with 42).
Meeting/disjoint pairs yield 10/14 types and 6/12 remaining distributions, all with $`e_H=2,3,4`$.
Fix a weight-42 word in $`H`$; its entire fibre sum four is at that word, $`a=6,a_P=0`$, so (7) gives $`D=0`$.
For each $`t=i\ge2`$ count only its partners of type one, the rest zero. Both-odd nontrivial pairs number 16 inside $`H`$, eight outside (63 and 48 nonzero singular words, 31 and 32 mixed pairs).
This determines the three remaining small pair counts. Impose $`P=88,\ L=-136+8B_3-32\lambda(c)`$.
For block lengths $`42,14,1`$, the total weight on all 15 coordinates outside the support of the weight-42 word is $`5+i+j`$. The singled-out bit is zero in $`H`$ and one outside $`H`$. Subtract that bit from $`5+i+j`$ to obtain the input weight on the 14-coordinate block. The two partners have complementary weights on the 42-coordinate block.
Add the trivial pair and impose a nonnegative multiple of 256 for all products of the three Krawtchouk polynomials with first degree even, first two degrees summing to at most six, third degree zero or one.
Both lists are empty. This finishes positive $`k`$ at nine.

## 12. The singular marks: secants, high weights and the sum of the marks

We now have $`k=0`$ and $`m=9,11,13,15`$. Put $`h=(m-1)/2,\ s=\sum Z`$. Two marked singular points $`A,D`$ with $`B(A,D)=1`$ give a hyperbolic plane with elliptic complement and five singular frame points $`f_i`$.
Write $`n=A+D`$. Remove the actual columns $`A,D`$ and add $`n+f_i`$ for all five. The projective line of $`\langle A,D\rangle`$ meets the quadric in exactly $`A,D`$, since $`q(n)=1`$. We call (18) the replacement along this secant. Its weight change is
```math
 2q(y)+4\big(1_{\{A,D,f_1,\ldots,f_5\}}(y)-1_{\{n\}}(y)\big). \tag{18}
```
For example the signed measure $`J`$ in parentheses has total six, evaluation weight $`2ab+w_F`$ for the two plane bits $`a,b`$; $`w_F=0,2,4`$ on zero, nonsingular, nonzero singular components.
The nonzero coefficients of the proposed change divided by $`-32`$ are $`(w_J-3-\chi)/4`$, equal to the removed/added column multiplicities with sign, and both sides vanish at zero.
If all four heights above $`n`$ were positive, every nonzero new weight would be at least 28, giving an injective length-60 encoder.
Thus that fibre has a zero. In particular this holds at any nonsingular $`n`$ with $`a(n)\ge7`$: its twelve incident singular points form six pairs $`z,z+n`$, so some pair is selected.

The only possible location for weight 44 is off the radical, with $`\Lambda=m-2a\le-13`$: $`m=13,a=13`$ or $`m=15,a\ge14`$.
For singular $`e\ne0`$, choose a singular partner $`e'`$ and elliptic four-space $`W`$ perpendicular to the plane.
The sixteen singular points pairing to one with $`e`$ are $`z_w=e'+w+q_W(w)e`$. For $`x=e'+x_0+(1+q_W(x_0))e`$, $`B(x,z_w)=1+q_W(x_0+w)`$, one at six labels.
At 13 with $`a(e)=13`$, the three missing labels span an affine plane with direction $`L`$. For each singular nonzero $`t\in W`$, $`t,t+e`$ must each evaluate to at least six.
Thus the three omitted bits cannot all agree, so $`L^\perp`$ is anisotropic and $`L`$ hyperbolic.
Translate its three labels to its three zeros; then $`a(x)=6-3=3<4`$. At 15 with $`a(e)=14`$, write $`d`$ for the difference of two missing labels and $`t_0+\epsilon e`$ for the remaining mark, $`t_0`$ singular.
For every singular nonzero $`t\perp t_0`$, $`t,t+e`$ each need seven, so $`B(t,d)=1`$. If $`t_0=0`$ this fails by the five-point relation, otherwise $`B(t_0,d)=1`$.
The six zeros of $`W`$ realize each nonzero difference once as an unordered pair. Two translations by labels differing by $`d`$ therefore put both missing labels at zeros.
Their nonsingular $`x`$'s each need a one from the last column since $`6-2<5`$, but its evaluations differ.

At 15 with $`a(e)=15`$ choose the unique missing point as $`e'`$. The three frequencies have size 14 and the $`v=0,1,2,3,8`$ counts are $`11,15,20,16,1`$.
The odd side is linear, $`v_0=-7`$ gives $`j_0=0`$, and each budget is 32. The 32 quadratics after zero constraints, using (15) on the odd side and the elementary cost at two, cost at least 24 each (`checks5/fifteen_scalar.py`).
At the unique eight the four entries are at most four with at most one four, since two weight-44 words differ in at most 26 bits but each nonzero radical word weighs 28.
Their squared sum is at most 26; the total three-group cost at this fibre is $`v^2-\sum_i T_i^2\ge38`$.
Thus $`72+38>96`$. This proves $`a(e)\le12,13`$ at 13,15 respectively, and rules out 44 throughout the remaining cases.

If $`m=11,15`$ and $`s=0`$, every nonzero $`v=a-h+2q`$ is positive odd. Put $`D_y=(v_y-1)/2`$ off zero and zero at zero (subscripts distinguish these multiplicities from the pair product $`D(c)`$).
The sums of $`a,a^2,aq,q`$ off zero are $`32m,16m(m+1),16m,36`$. Thus the sums of $`v,v^2,D,D^2`$ are $`109,295,23,35`$ or $`111,303,24,36`$.
The quadratic $`g=a/2-(h+1)/2+q\bmod2`$ agrees with $`D\bmod2`$ off zero and has value 1 or 0 at zero.
Its weight at most 24 can only be 0,16,24. At zero weight $`\sum D^2\ge2\sum D`$, at 24 all positive $`D`$'s would be one.
At 16 its support $`A`$ is an affine four-flat. Writing $`D=1_A+2b`$ off zero gives $`\sum b=4,\ \sum b^2+\sum_A b=5`$ since $`\sum\binom D2=6`$; hence $`b=1_U`$ for four distinct points.
Fourier transformation gives $`w_D(p)=10-2\chi(p)+8\,1_Z(p)`$ off zero, where $`w_D`$ denotes evaluation weight with multiplicities $`D`$.
Thus $`w_D/4\bmod2=q`$. But $`w_A`$ is eight-divisible, so $`w_U`$ is even and $`w_U/2\bmod2=q`$.
The four points have zero sum and form an affine plane, giving weight two at 48 characters, whereas $`q=1`$ at 36.
Thus $`s\ne0`$ for 11,15.

For nonzero singular $`s`$, choose singular partner $`a_0`$ and elliptic four-space $`W`$; let $`K=s^\perp`$.
If $`h`$ is odd and $`s\in Z`$, put $`D=(v-1)/2`$ off zero on $`K`$ and $`D(0)=0`$. Its total is 7 or 8 since the sums of $`a,q`$ are $`16(m-1),20`$.
Its parity corrected at zero by $`(h+1)/2\bmod2`$ is quadratic on five variables, of support at most eight.
If nonzero it is an affine three-flat, whose evaluation weights are multiples of four. But $`\widehat D(p)=(h+1)/2-8n_p-\widehat{\chi|_K}(p)/2`$ for nonzero $`p`$, where $`n_p`$ counts restricted columns; at $`p(s)=1`$ the Gauss term vanishes and the evaluation weight is two modulo four.
If $`h`$ is even and $`s\notin Z`$, use the affine half $`a_0+K`$ instead. Here $`\sum a=16m,\sum q=16,\sum D=8`$; its parity is quadratic (use $`\lfloor a/2\rfloor\bmod2`$).
A nonzero parity again gives a three-flat, but $`\widehat D=4\bmod8`$ at $`p(s)=1`$ by the affine quadratic Gauss sum.
In the zero-parity alternative the first case at eleven is impossible at zero; elsewhere $`D=2D'`$ with total $`D'=4`$.
At the ten nonsingular characters from $`W`$, $`\widehat D=0`$: both potential column lifts are nonsingular; in the first case the constant four cancels the Gauss term, in the affine case that term vanishes.
The five singular frame points of $`W`$ would thus evaluate on $`D'`$ to five length-four vectors at pairwise distance two (all pair sums are nonsingular), or five orthogonal sign vectors in $`\mathbb R^4`$.
Thus for **singular $`s\ne0`$**, $`s\in Z`$ at 9,13 and $`s\notin Z`$ at 11,15.

## 13. The auxiliary quadratic for nonzero $`s`$

Let $`s\ne0,\ \epsilon=(-1)^{h+1},\ \rho=\lceil h/2\rceil,\ Y=1_Z+\epsilon1_s`$, a signed multiplicity. Put $`D_y=\lfloor v_y/2\rfloor`$ off zero, $`D_0=0`$. Since $`a(y)\bmod2=B(s,y)`$,
```math
 D_y=a_Y(y)/2+q(y)-\rho,\qquad w_D(p)=16+4q(p)+8Y(p)\quad(y,p\ne0). \tag{19}
```
Indeed $`\sum D=36+\rho`$ and $`\widehat D(p)=\rho-16Y(p)+4\chi(p)`$. The parity $`g=a_Y/2+q-\rho\bmod2`$ is quadratic, since switching the sign of a bit adds a linear term after halving.
Put $`A=\{g=1\}`$, $`D=1_A-1_A(0)1_0+2b,\ b(0)=0,\ B_0=\sum b,\ P_2=\sum\binom D2`$. Then
```math
 2B_0=\sum D+1_A(0)-|A|,\qquad
 \sum b(b-1)+\sum_A b=(P_2-B_0)/2. \tag{20}
```
Use $`\sum w_D^2=16[(\sum D)^2+\sum D^2]`$, (19), the singular-$`s`$ membership established above, and the possible quadratic weights.
At $`m=9`$, $`\sum D=38,\ P_2=5,7`$ for singular/nonsingular $`s`$; the possible $`(|A|,B_0)`$ are $`(28,5),(32,3),(36,1)`$, and additionally $`(24,7)`$ for nonsingular $`s`$.
At 11,13 the total is 39, at 15 it is 40; in all three $`P_2=6,8`$ and the pairs are $`(28,6),(32,4),(36,2),(40,0)`$, plus $`(24,8)`$ for nonsingular $`s`$.

At 40, $`b=0`$ contradicts $`P_2>0`$. At 32 a balanced quadratic has Walsh support an affine flat of dimension its polar rank $`0,2,4`$, avoiding zero.
Thus $`w_A/4\bmod2`$ is zero or a codimension-two flat indicator (use $`w_A=16+\widehat{(-1)^g}/4`$ off zero).
From (19), $`q=w_A/4+w_b/2\bmod2`$, with $`w_b`$ even of length at most four. The two polar ranks are at most two each, below six.
At 36 write $`w_A=16+4Q^*`$ off zero with $`Q^*(0)=0`$. Again $`w_b`$ is even; total one at nine is impossible.
Total two requires a doubled nonzero $`u`$. Then (20) excludes $`P_2=8`$ and $`s`$ is singular. From $`q+2Y=Q^*+B(u,\cdot)`$ as integers, $`Y=1_{\{q=0,\ B(u,\cdot)=1\}}`$.
Its size is 16 or 12 for singular/nonsingular $`u`$. At 15 singular $`u`$ would have $`a(u)=15`$, excluded in Section 12.
At 11 and 13 the marks are these twelve points minus $`s`$, or plus $`s`$, respectively. In each the isometry class of $`(u,s)`$ is fixed by their quadratic values and product, by Witt extension.
Here $`v_u=8,\ a(u)=11,12`$; (18) forces a zero among the four heights. Grouping zero with a largest height (three or four) makes both half sums at least three for some frequency.
Use (15) with this extra requirement at $`u`$, on all 64 characters. On the even side the scalar vanishes at zero-height points; the side containing the origin has constant $`(n-2h)/4\bmod2`$.
Odd-side linear terms can be cleared by changing section, including the constant if that side is affine.
The quadratic parts agree on the two parallel slices. The fixed-model enumeration gives:

| $`m`$ | $`n`$ | Scalar forms | Least lower bound | Budget |
|---:|---:|---:|---:|---:|
|11|10|32|48|40|
|11|14|32|34|30|
|11|18|32|24|22|
|13|12|16|40|36|
|13|16|16|35|27|

This is `checks5/rank36_scalar.py`. Only auxiliary weights 28 or 24 remain, the latter only with nonsingular $`s`$.

**Nine, zero sum.** We dispose separately of $`m=9,\ s=0`$. If a nonzero quotient point were in the kernel of evaluation on the nine marks, it would have $`a=0`$, giving $`v=-4+2q<0`$ by (8). Thus evaluation is injective. Its image is even, with all weight-two words nonsingular. In its three-dimensional check space take $`\mathbf1`$ and two checks giving four labels. The two smallest multiplicities sum to at least three by projectivity, so the sorted partitions are 0333,1233,1224,2223. All four block parities agree. Here and below $`E_j`$ in an expression for coordinate blocks means the even space on $`j`$ coordinates, distinct from the earlier support notation. Write $`J`$ for the alternating pairing on a binary plane.

- For 0333 and 1233 choose two length-three even blocks $`U_1,U_2`$, anisotropic planes. Their common perpendicular $`K`$ contains the three remaining distinct singular marks, so is a totally singular plane. The $`U_i`$ identify with $`K^\perp/K`$; their two sections differ by an isomorphism onto $`K`$. In coordinates $`q(k,l,w)=J(k,l)+1_{w\ne0}`$, take $`U_1=(0,0,w), U_2=(w,0,w)`$. Their columns therefore have forms $`(\omega j+\alpha_jj,j,j),(\beta_jj,j,0)`$ for the three nonzero $`j`$, with $`\omega`$ a three-cycle (use singularity). Both triples sum to their common block-parity point $`g_0\in K`$, zero for 0333 and the single mark for 1233. Each bit system $`\sum\alpha_jj=\sum\beta_jj=g_0`$ has two complementary solutions. The isometry $`k\mapsto k+l`$ absorbs the complement of $`\beta`$, and reversing the cycle absorbs the complement of $`\alpha`$; the cycles are conjugate fixing $`g_0`$.
- At 1224 the length-four even space has the half-weight form, radical its singular all-one $`r`$, and an anisotropic plane $`W`$ from three coordinates. The perpendicular of this three-space is $`\langle r\rangle+H`$ with $`H`$ hyperbolic; its five nonzero singular points give all external marks $`r,i,i+r,j,j+r`$. The internal marks sum to $`r`$ and are $`d+w+L(w)+(q_W(w)+q_H(L(w)))r`$, $`d`$ a singular partner of $`r`$ perpendicular to $`W,H`$. Their $`H`$-sum makes $`L`$ affine; shifting $`d`$ by $`a+q_H(a)r`$ and $`z\in H`$ by $`B(a,z)r`$ clears the constant. The $`r`$-coefficient sum $`1+\det L=1`$ gives rank at most one. The two external pairs give weight-two nonsingular words $`j+L^*j,i+L^*i`$, so neither adjoint value vanishes. The image is the $`i+j`$ line and a basis change in $`W`$ fixes the remaining coefficient.
- At 2223 the three-block gives an anisotropic $`U`$ with hyperbolic complement $`W`$. The three pairs in $`W`$ have common sum $`g_0\ne0`$. If singular, only four other singular points in the grid $`g_0^\perp`$ could serve as six endpoints. Write $`W=A_1\perp A_2`$ as anisotropic planes with $`g_0\in A_1`$. The six columns are $`a+d_i,a+g_0+d_i`$ for $`0\ne d_i\in A_2`$ and $`a\in A_1\setminus\{0,g_0\}`$. The three internal $`W`$-components are nonsingular and sum to $`g_0`$, hence are $`w,w,g_0`$. The word supported on external pair $`i`$ has $`W`$-component $`g_0+d_i`$ singular and must itself be nonsingular. Thus $`B(g_0+d_i,w)=1`$ is needed for each $`i`$, forcing $`w\in A_1\setminus\{0,g_0\}`$. This fixes the model.

At nine, regardless of $`s`$, $`U_0=39`$ in the radical inequality of Section 10 gives $`T(r)\le2`$; sum three gives group sizes $`20,16,12`$ or $`16,16,16`$.
Here $`v`$ is even and the three quadratic half-parities sum to zero, vanish at $`v=0`$ off the origin, and have constant $`(n-8)/4\bmod2`$.
Each costs at least $`\sum_{v>0}(v-1)b_\xi`$. For a fibre take unordered four-part partitions, requiring a zero where (18) applies and $`22+4q+2v-9T\ge0`$ by (7).
The three half-parities are the parities of one entry plus each of the other three, up to order.
Sum the least compatible $`v^2-\sum T_i^2`$. The free scalar dimensions are 4,4,5,5. No first profile survives; at $`16,16,16`$ only the all-zero triple remains, with bounds 72,72,64,64 against 72 (`checks5/nine_zero.py`).
Thus $`f`$ descends; **the six-variable second moment bound in Section 1** requires at least eight support points.
No nonzero $`v\le2`$ or $`v=6`$ fibre can support it (at six use the zero forced by the secant replacement (18), $`q=1,a=8`$). The last two models offer only six $`v=4`$ fibres.
In the first two, nine such fibres each cost at least eight off support or twelve on support (no single four by (7)), exhausting 72 even with none on support.
This excludes zero sum at nine.

## 14. Nonzero sum: the nine small models and their costs

For $`|A|=28`$, $`g`$ is nondegenerate, $`w_A=16-4Q^*`$ off zero. Consequently
```math
 w_b/2=q+Q^*+2Y\quad\text{as integers off zero}. \tag{21}
```
At nine, $`b`$ is a set of five distinct points by (20), evaluating in the even five-space. Its kernel $`K`$ is totally singular except for $`s`$ when nonsingular; in that case $`Y(s)=-1`$ forces $`s\in K`$.
A three-space cannot be totally singular here or have just one value-one point. Thus $`K`$ has dimension two and the image is full.
Away from $`K`$, $`Y=1`$ exactly at singular lifts of the five weight-four directions $`F_i=\mathbf1+e_i`$.
When $`s`$ is nonsingular the kernel is hyperbolic, $`W=K^\perp`$ elliptic, and exactly two $`F_i`$ are singular in $`W`$ (three or one singular lifts, total nine).
Its five-point frame consists of these, say $`F_1,F_2`$, and three weight-two edges with odd endpoints 1,2.
They form a three-edge path between those endpoints; relabel the intermediate vertices. When $`s`$ is singular, $`K`$ is totally singular with anisotropic $`L=K^\perp/K`$.
As $`|Y|=8`$, exactly one $`F_i`$ belongs to $`L`$; the other two nonzero directions in $`L`$ are disjoint pairs, say 12,34, summing to $`F_5`$.
The remaining $`F_i`$ have restrictions $`l_1,l_1,l_2,l_2`$ on $`K`$, independent. Choose orthogonal singular lifts of $`F_1,F_3`$ by shifting in $`K`$.
In coordinates $`q=k'\cdot l+1_{w\ne0}`$, $`Y`$ is the singular lifts of $`(l,w)=(l_1,0),(l_1,u),(l_2,0),(l_2,v)`$ for independent $`u,v`$.
Add $`s`$ to $`Y`$. In $`K`$ it is a basis direction or their sum by interchange. Outside $`K`$ it cannot lie in $`K^\perp`$; for $`l=l_1`$ take $`w=v`$, for $`l=l_1+l_2`$ take $`w=0`$.
Indeed each pair of lifts can be interchanged independently, shifting $`w`$ by $`u,v`$ according to $`l`$; taking the new singular lifts orthogonal gives an isometry.
Adding the alternating image of $`l`$ to $`k'`$ interchanges its two remaining choices.

For $`|A|=24`$, $`s`$ is nonsingular and $`b`$ comprises seven distinct points disjoint from $`A`$. The rank-four auxiliary has Walsh support on a four-space $`L`$; at nonzero points
```math
 w_A=12\quad(p\notin L),\qquad w_A=16-8Q_L\quad(p\in L),\qquad
 q_b=w_b/2\bmod2=q+1_{V\setminus L}. \tag{22}
```
Here $`Q_L`$ is hyperbolic for nine ($`g(0)=0`$). The last added form has polar rank two and radical $`L`$, so $`q_b`$ has rank at least four.
If the evaluation rank is six, identify $`V=E_7`$ with half-weight $`q_b`$ hyperbolic. $`K=L^{\perp_b}`$ must be totally isotropic: a nondegenerate plane would cancel the added polar form there.
The sign sum of $`q`$ is $`2\sum_L(-1)^{q_b}-8=-8`$, so $`q_b|_K\ne0`$. Its two checks give three nonzero label multiplicities even; $`2,2,2`$ gives $`q_b|_K=0`$.
A basis thus consists of disjoint masks of sizes $`2,2`$ or $`4,2`$, leaving $`f_0=3,1`$ free positions.
If $`s\notin L`$, (19) forces zero evaluation; thus $`s\in L`$ of weight two and $`Q_L(s)=1`$. All other twos in $`L`$ have $`Q_L=0`$, all sixes have $`Q_L=1`$.
The six points $`\Omega_L=\{Q_L=1\}`$ form two zero-sum triples, with $`f_0,1,5-f_0`$ points of weights $`6,2,4`$.
Each active coordinate occurs twice in each triple, by $`b\cap A=\varnothing`$ and the four-dimensional Gauss sum.
At $`f_0=3`$ all seven are active, so triple weights are $`6,6,2`$ and $`6,4,4`$; the first is $`F_i,F_j,e_i+e_j=s`$ using two free indices (now $`F_i`$ misses only $`i`$ in seven positions).
The other two fours share the third free position and divide the remaining six into one fixed pair and one of $`i,j`$ each.
At $`f_0=1`$ the free position is inactive; the weights are $`6,2,4`$ and $`4,4,4`$. The last triple's zero pairs form a matching comprising the size-two block and a partition of the four-block.
The pair $`s`$ must cross the latter partition to avoid repeating a four. This determines the two models.

For rank less than six the image has polar rank four. Its pullback radical $`K`$ meets $`L`$ trivially by nondegeneracy of $`q`$, giving $`V=K\perp_q L`$.
Outside $`L`$ only $`s`$ can evaluate to zero. Thus rank is five with kernel $`\langle s\rangle`$, image $`E_4\oplus E_3`$ (the second check and complement have weight at least three).
Its inner-product radical is the full four-block, half-parity zero there, hence $`K`$ is anisotropic for $`q`$.
Represent $`L`$ by two planes with coordinates $`x,y`$ corresponding to $`E_4/\mathbf1,E_3`$, each anisotropic.
Lift the first by an even triple padded by zero, adding a multiple $`\lambda`$ of the four-block.
Changing the padded position absorbs any linear dependence on $`x`$, leaving $`\lambda(y)`$. For $`x\ne0,y=0`$, weight two forces $`Q_L=0`$; at $`x=0,y\ne0`$, $`w_b=2+4\lambda(y)`$ gives $`Q_L=\lambda(y)`$.
Thus $`Q_L=x\cdot y+\lambda(y)`$ in dual bases by nondegeneracy, with $`\lambda=0`$ or one coordinate.
In all these models recover $`8Y=w_A+2w_b-16-4q`$, then $`Z`$ from $`Y,s`$.

**Cost check for nonzero $`s`$.** The following procedure applies also at 11,13,15. From each fixed $`q,Z`$ calculate $`v=a-h+2q`$. On the even side obtain scalar quadratics vanishing at zero-height points by linear elimination, imposing the origin constant on whichever side contains zero. Normalize the odd side as in Sections 10 and 13. In (15) on the full space all 64 phase counts are zero or 64, so their interval bounds apply. First discard forms whose individual lower bound exceeds (14). For each remaining form compute a rational lower bound for costs on $`v<4`$ by temporarily pricing costs on $`v\ge4`$ at zero. On the even side require the three scalar bits to sum to zero; on the odd side they were independently normalized. For $`v\ge4`$ use the minimum joint cost $`v^2-\sum T_i^2`$ over unordered partitions, respecting compatible parities and the zero required by (18). At $`k=0`$, (7) simplifies for any entry $`i=T(c)`$ to
```math
 D(c)=22+4q+2v-9i. \tag{23}
```
The three pairs with a nonzero radical word already contribute at least the oppositely sorted dot product of the three other heights and three root heights.
Reject any partition violating this, then add the fibre bounds to the certified low-fibre bound.
The verifier asserts exact divisibility in (14) before comparing.

At nine the profiles $`20,16,12`$ and $`16,16,16`$ have budgets 74 and 72. In order, the models of auxiliary weight 24 (rank six free 3,1; rank five $`\lambda=0,1`$), weight 28 nonsingular $`s`$, and weight 28 singular $`s`$ (two kernel choices, one nonzero $`l_i`$, both $`l_i`$) give the following lower bounds.
A dash indicates an empty list.

|Models|Profile $`20,16,12`$|Profile $`16,16,16`$|
|---|---|---|
|24, rank six|–, 88|96, 96|
|24, rank five|–, –|112, 108|
|28, nonsingular|–|100|
|28, singular|–, –, –, –|112, $`328/3`$, 96, 96|

These are rational minima from `checks5/nine_nonzero.py`. This completes all cases at nine.

## 15. Six auxiliary points for eleven, thirteen and fifteen marks

Suppose $`|A|=28,\ s\ne0`$. In (20) the left side is zero or one, so the six auxiliary points are distinct.
In (21) a nonzero kernel point is singular, except that a nonsingular $`s`$ at thirteen must itself lie in the kernel.
The minimum weight of a nonzero quadratic on the kernel bounds its dimension by two (as in Section 14).
The evaluation image in $`E_6`$, the even space, therefore has rank four or five. Write $`u=\mathbf1_6`$.
In a weight-two direction $`Y=0`$; in weight four it selects exactly the singular lifts; in weight six it selects both types since $`q+Q^*\le2`$.
At eleven and fifteen, $`Z=Y-\{s\}`$. Thus a nonsingular $`s`$ must be the unique nonsingular lift of $`u`$; for singular $`s`$, all of $`Y`$ is singular.

**Rank four.** The two checks are the all-one check and a check of weight at least three, also after complementation. The image is $`E_3\oplus E_3=X\oplus X'`$. There is no six; the nine fours have both components nonzero. If $`s`$ is singular, the kernel $`K`$ is a totally singular plane and $`L=K^\perp/K`$ is anisotropic. If $`d`$ of the nine directions belong to $`L`$, counting singular lifts gives $`|Y|=2(9-d)`$. Thus $`d=3`$ at eleven and thirteen, and $`d=1`$ at fifteen. For $`d=3`$, $`L`$ is the graph of an isomorphism. Use quotient coordinates $`\ell=x+y,w=x`$, and dual coordinates $`k`$ on $`K`$; then $`q=k\cdot\ell+1_{w\ne0}`$. Indeed choose singular, mutually orthogonal lifts dual to $`K`$ in a Witt decomposition. The selected lifts are singular with $`w\notin\{0,\ell\}`$. At eleven normalize $`s\in Y`$ using simultaneous basis change on $`\ell,w`$ and an alternating shift of $`k`$. At thirteen the extra $`s\notin Y`$ lies either in $`K`$, or over $`\ell\ne0,\ w=0,\ell`$, interchanged by swapping $`x,y`$. For $`d=1`$, $`L`$ is spanned by one point of each axis. Write the two pairs as $`(w_i,\ell_i)`$; take singular lifts where both pairs are nonzero. For the deleted point $`s`$ at fifteen the weight of $`\ell`$ is one or two: use $`w_i\mapsto w_i+\ell_i`$ and exchange the planes. These basis changes lift by the same Witt decomposition.

For nonsingular $`s`$ the missing six excludes eleven and fifteen. At thirteen $`K`$ is hyperbolic with nonsingular point $`s`$; its orthogonal complement $`W`$ is an elliptic four-space.
If $`j`$ of the nine directions are singular in $`W`$, $`3j+(9-j)=13`$, so $`j=2`$. Three of the five singular frame points are on the axes; no axis contains three, since they would sum to zero.
With $`a,b`$ on one and $`d`$ on the other, the remaining points have components $`(a,e),(b,e+d)`$, forced by the sum and nonzero components.

**Rank five, nonsingular $`s`$ at eleven or fifteen.** Write the kernel as $`\langle z\rangle`$. The singular $`z`$ pairs to one with $`s`$, since only one lift of $`u`$ is nonsingular. On $`E_6`$, $`B(z,\cdot)`$ is parity on a subset of size one or three up to complement. Its kernel $`L`$ identifies with the elliptic complement $`W=\langle z,s\rangle^\perp`$. Outside $`L`$ each relevant direction contributes one singular lift; inside $`L`$ each relevant singular direction contributes two. For size one, $`L=E_5`$ has five relevant weight-four directions $`F`$; eleven are outside. The singular frame has $`(m-11)/2=0,2`$ common points with $`F`$. At zero its five weight-two edges form a pentagon (a simple even graph on five vertices with five edges); at two the other edges give the three-edge path of Section 14. For size three, $`L=E_3\oplus E_3`$ has nine relevant directions and seven are outside. Its intersection count $`(m-7)/2`$ is two or four. Two gives the preceding axes description. At four there is one axis point $`a`$ and four grid points. Their second components sum to zero, giving two points in each of two columns. The missing first components of these columns are distinct and sum to $`a`$, which determines the model up to permutation.

**Rank five, singular $`s`$.** At eleven and fifteen, $`z`$ and both lifts of $`u`$ are singular, so the check $`B(z,\cdot)`$ is parity on two coordinates. The elliptic form on $`L=E_2\oplus E_4`$ has a singular frame containing $`u`$. Eight high directions are outside $`L`$, so the number of high frame points is $`(|Y|-8)/2=2,4`$. Let $`a`$ be the full first pair. In $`L/\langle u\rangle\simeq E_4`$, the four other frame images are distinct nonzero points with sum zero, an affine plane. Their representatives of weight two are edges on the four coordinates, except that the full four has representative $`a`$. An odd number (one or three) of representatives must be changed by $`u`$; the frame sum then forces the original four representatives to sum to zero. This excludes the full-four image. The plane is the four crossing edges of a $`2+2`$ cut. Denote by $`e`$ the unique edge lifted differently.

At eleven an inside $`s`$ projects to $`u`$ or $`u+e`$. To see that the two lifts in each orbit are interchangeable, take an outside reference direction using one first-block coordinate and one endpoint of $`e`$.
A permutation acting by $`P`$ on $`L`$ and shifting the reference by $`v_0`$ changes the $`z`$-component of a singular lift of $`w`$ by $`B_W(Pw,v_0)`$, using the section perpendicular to the reference.
Interchanging the first pair gives $`P=1,v_0=a`$, with $`B_W(a,u+e)=1`$ since $`a+u+e`$ is the opposite edge in the frame.
Exchanging the cut sides and endpoints of $`e`$ fixes $`u`$ and gives $`v_0=e,\ B_W(u,e)=1`$. Outside $`L`$, the missing coordinate of the three occupied positions in the four-block is an endpoint of $`e`$ or is not; the cut stabilizer is transitive within each pair.
This gives four models.

At fifteen the frame now contains $`e`$ and the three $`u+p`$ for other crossing edges. Inside there are $`u`$, $`u+p`$ opposite, and $`u+p`$ adjacent to $`e`$.
The lifts interchange for $`u`$ as before and for the opposite edge by $`B_W(a,u+p)=1`$ since $`a+u+p=e`$.
For an adjacent edge retain both lifts, giving evaluation weights of $`Y`$ at $`s`$ equal to 8 and 12.
Outside, again distinguish the missing endpoint. These are six models. At thirteen add a singular point outside the twelve-point $`Y`$ from eleven.
Inside the possibilities are kernel $`z`$, opposite edge $`p`$ (interchangeable lifts by $`a+p=u+e`$), and adjacent edge (both lifts; evaluations 10 and 6).
Outside use the single occupied position in the four-block, distinguishing endpoint or not. These give six models.

Finally, at thirteen with nonsingular $`s`$ and rank five, the kernel is $`\langle s\rangle`$. Both lifts of $`u`$ are singular, so $`B(s,u)=1`$, where the pairing is on the image.
A lift $`d`$ of $`u`$ gives a hyperbolic plane with $`s`$. In the parity kernel $`L`$ (size-one or size-three check) representing its elliptic complement, each weight-four direction gives one singular lift; outside take both lifts over $`u`$ and above the singular weight-two directions translated by $`u`$.
For size one, $`13=5+2(1+3)`$ gives three edges and two common frame points, hence the path. For size three, $`13=9+2(1+1)`$ gives one axis point and four grid points, the two-column case above.

## 16. Eight auxiliary points for eleven, thirteen and fifteen marks

Now $`|A|=24,\ s\ne0`$; $`s`$ is nonsingular and the eight distinct auxiliary points are outside $`A`$.
Use (22): the Gauss sign of $`Q_L`$ is $`(-1)^{g(0)}`$ by Fourier inversion, elliptic for eleven and thirteen, hyperbolic for fifteen.
At eleven and fifteen $`Y=Z+1_{\{s\}}`$ is nonnegative. Outside $`L`$, $`w_A=12`$ and $`w_D\ge16`$; thus a kernel point must be in $`L`$.
There it belongs to both polar radicals of $`q_b`$ and $`1_{V\setminus L}`$, contradicting nondegeneracy of $`q`$.
The image is a six-dimensional subspace of $`E_8`$; the other check and its complement have weight at least three.
The two block spaces are $`E_3\oplus E_5`$ and $`E_4\oplus E_4`$.

**Odd block sizes.** Each odd block is elliptic for half-weight, so $`q_b`$ is hyperbolic. As in Section 14, $`K=L^{\perp_b}\subset L,\ q_b|_K\ne0`$. Outside $`L`$, $`s`$ would require an unavailable weight eight. In $`L`$, $`s`$ has weight six and $`Q_L(s)=0`$; other nonsingular points of weights two and six have $`Q_L=0,1`$, respectively. At eleven the five-point singular frame $`\Gamma`$ of $`Q_L`$ uses each auxiliary coordinate exactly twice: $`g(b_i)=0\ne g(0)`$, and the character sum on $`L`$ with sign $`Q_L+B(b_i,\cdot)`$ is $`4(-1)^{g(b_i)}=4`$. Its row weights therefore total 16: one six $`s`$, three twos and a four. Twos correspond to pairs in a block with equal two-bit $`K`$-check labels; three equal labels would give a zero-sum triple in the frame. The three pairs are disjoint; labels sum to zero in each block. Three distinct nonzero labels on the three-block would leave too few pairs in the five-block. Hence the three-block has one pair and a zero singleton, the five-block two pairs of distinct nonzero labels and a zero singleton. If all three pair labels differed then $`q_b|_K=0`$. Call the equally labelled pairs $`t_1,t_2`$ (short, long block), the remaining pair $`t_3`$. The frame sum requires $`s+t_1+t_2+t_3`$ of weight four. Both positions missing from $`s`$ are in the pairs, and equality of their labels places them in $`t_1,t_2`$. This fixes the model.

At fifteen the six points $`\Omega=\{Q_L=1\}`$ make two zero-sum triples. Write $`f`$ for the number of sixes in $`L`$, $`t`$ for the number of inactive coordinates there.
The six rows of $`\Omega`$ include all $`f-1`$ weight-six words other than $`s`$, and the remaining $`7-f`$ rows have weight four. An active coordinate occurs twice in each triple by Fourier inversion. Thus $`22+2f=4(8-t)`$, and each triple has $`2-t`$ sixes.
Denote the nonzero labels by $`a,b,c=a+b`$. They sum to zero in each block; their global multiplicities are even by total isotropy.
Rank two and $`q_b|_K\ne0`$ give the following list (superscripts indicate multiplicities). With $`abc`$ in the short block the three long multiplicities are odd, and global $`2,2,2`$ is excluded by $`q_b|_K`$.
With $`0^3`$ or $`0a^2`$ in the short block the nonzero long multiplicities are even. A six $`F_{ij}`$ omits equally labelled positions from the two blocks.

|Short block|Long block|$`f`$|$`t`$|
|---|---|---:|---:|
|$`0^3`$|$`0a^2b^2`$|3|1|
|$`0a^2`$|$`0^3b^2`$|3|1|
|$`0a^2`$|$`0a^2b^2`$|5|0|
|$`abc`$|$`a^3bc`$|5|0|
|$`0a^2`$|$`0b^4`$|1|2|

In the first two rows the seven active positions comprise three free positions of even parity and two fixed pairs.
The three sixes miss the inactive position and one free position each. The two sixes other than $`s`$ occupy different triples.
For the six missing $`i`$, the two fours in its triple each use $`i`$, a different other free position and a different fixed pair.
For the two missing indices $`i,j`$, the words using $`i,j`$ must have different fixed pairs to avoid repetition.
Interchanging $`i,j`$ exchanges the assignments while preserving blocks. In the third and fourth rows each triple has two sixes whose omitted pairs are disjoint.
In the third the allowable omitted pairs form an isolated edge and a four-cycle. If $`s`$ omitted the isolated edge, the two matchings would sum to the same four; thus it omits a cycle edge, and the disjoint pairing of the others is determined.
In the fourth the edges form a three-star and two isolated edges; $`s`$ omits a star edge, and the two remaining star edges pair with the isolated ones up to a leaf exchange.
In the last row the six active positions have even blocks of sizes two and four. The zero pairs of the three fours in either triple form a perfect matching containing the two-block.
The triples share a word, impossible.

**Even block sizes.** The two full blocks span the radical $`K`$ of $`q_b`$, where half-weight is zero; $`V=K\perp_q L`$ and $`K`$ is anisotropic. At eleven and fifteen only $`s`$ can be the full word. Write plane coordinates $`x,y`$ on $`L`$. Use the even triple for each, padded by a zero and complemented according to $`\lambda(y),\mu(x)`$; changes within each block absorb its own linear term. The two planes are anisotropic for $`q|_L`$. The twos and sixes give $`Q_L=P(x,y)+\mu(x)+\lambda(y)`$ for a nonsingular bilinear pairing, which in dual bases is $`P=x\cdot y`$. At eleven $`\Gamma`$ contains no six and its total weight is 16, hence exactly two twos. Both linear coefficients are nonzero and their dot product is one by ellipticity. Dual basis change fixes both as first bits. At fifteen $`Q_L`$ is hyperbolic: the two coefficients are both zero, just one nonzero, or both nonzero with dot product zero. These are three possibilities up to dual bases and block exchange.

**Thirteen.** Here $`Y=Z-1_{\{s\}}`$; the five frame weights again total 16. For an injective evaluation the even-block case has a nonsingular full word outside $`L`$, where only four or zero is possible. In the odd-block case $`s`$ is a two in $`L`$ with $`Q_L(s)=1`$. The frame weights are $`2,2,4,4,4`$; there are three twos in $`L`$ and five sixes since $`q_b=1`$ on eight points there. Use rows three and four of the label table.

In row three the bits of the zero-labelled positions agree, say $`i`$; the parities on $`t_1,t_2,t_3`$ are $`i,i,0`$.
Two frame fours must have $`i=1`$; each uses the zero positions and one from each of $`t_1,t_2`$.
To use each $`t_3`$-position twice, $`t_3`$ is a frame two. Thus $`s=t_1`$ or $`t_2`$; the other four is $`s+t_3`$ and the two $`i=1`$ words choose complementary positions in both pairs.
In row four label the triple positions $`1,2,3`$ and set $`s=12`$. Frame twos are $`13,23`$ so none of its fours uses position 3.
In the short block write bits $`\alpha,\beta,\gamma`$; in the long block let $`i,j`$ be the two usable triple bits and $`\beta',\gamma'`$ its two singleton bits.
Parities give $`\alpha=\beta+\gamma=i+j,\ \beta'=\beta,\ \gamma'=\gamma`$. For $`(\beta,\gamma)=(1,1)`$ the four uses both labels $`b,c`$ twice; for $`10,01`$ it uses the short $`a`$, the corresponding repeated label twice, and one of $`i,j`$.
Each type occurs once and the choices of $`i,j`$ differ. This fixes one model.

In the noninjective case the polar rank is four and $`V=K\perp L`$; only $`s`$ can be in the kernel, as in Section 14.
The full word would lift to $`K`$, but outside $`L`$ nonsingular weights can only be four or zero, singular ones two or six.
The rank-five image has three checks including parity. Its four multiplicities of the two remaining check labels have their two smallest summing to at least three.
They are $`1,2,2,3`$ or $`2,2,2,2`$, the latter admitting the full word. Thus there are blocks $`S,P,B,D`$ of sizes $`1,2,2,3`$ with equal parities; the image radical $`w=P+B`$ has half-weight zero and $`K`$ is anisotropic.
Since $`s\notin L`$, the two twos in $`L`$ are in $`\Gamma`$. Its image complements $`\langle w\rangle`$; call the pair it contains $`P`$, the two used $`D`$-coordinates $`D_1,D_2`$.
Its defining check is one $`B`$-bit equal to the $`D_3`$-bit: on the even-parity part these values are prescribed, and exchanging the two $`B`$-positions absorbs the remaining choice.
Thus the frame twos are $`P,D_1+D_2`$; two frame fours use all four blocks once. The remaining even four is $`B+D_3+D_1`$ up to exchange, since $`P+D_1+D_2`$ is a frame sum and the other possibilities fail the check.
The odd rows split both pairs and split $`D_2,D_3`$; the check fixes their correspondence and exchange within $`P`$ fixes the rest.
This determines $`q,w_A,w_b`$ also in this model.

## 17. Rational cost certificates for the large nonzero-sum models

For eleven marks, $`h=5`$. The even-$`v`$ side is the affine coset $`V\setminus K`$, and the odd-$`v`$ side is the linear space $`K=s^\perp`$. In the common coordinates on these parallel slices the two scalar restrictions have the same quadratic part. On $`K`$ a change of section removes the linear terms and leaves the constant $`(n-10)/4\bmod2`$.
Root heights at group length $`n`$ are $`(29-m-n)/4`$. By the root sum two, profiles $`(18,18,10),(18,14,14)`$ give total budgets 84 and 82.
By (18), a fibre with $`q=1,\ a=v+h-2\ge7`$ must have a zero. Apply the cost check in Section 14.
An empty feasible list is denoted by a dash.

|Auxiliary model at eleven|Budget 84: lower bound|Budget 82: lower bound|
|---|---:|---:|
|24, odd blocks|100|94|
|24, even blocks|124|106|
|28, rank four, singular $`s`$|–|99|
|28, rank five, nonsingular $`s`$, check size one|328/3|314/3|
|same, size three|100|290/3|
|28, rank five, singular $`s`$, inside $`u`$|–|106|
|same, inside $`u+e`$|–|94|
|same, outside, missing endpoint|92|84|
|same, outside, missing nonendpoint|92|88|

Every entry exceeds its column budget or has empty domain. Thus eleven is excluded.

At fifteen the lengths are $`14,14,14`$, budget 96. At thirteen the lengths are $`16,16,12`$, budget 90.
For several rows we sharpen the bound. Index the heights above a nonzero quotient point $`y`$ by $`T_{y,i}`$, $`1\le i\le4`$. Their original $`t`$-values are $`t_{y,i}=2T_{y,i}+1-q(y)`$.
Write $`C_R=\sum_{r\in R\setminus\{0\}}t(r)^3=3,29`$ at fifteen, thirteen respectively. Without a 42 the nonsingular heights are at most three, and (2) gives $`\sum_{y\ne0,i}t_{y,i}^3\le6117-24\cdot11-C_R`$.
With a 42 represented by $`c`$ above $`e`$, $`q(e)=1,\ v_e\ge5`$, its partition includes four, and (23) gives $`D(c)=2(v_e-5)`$.
In each nontrivial pair write the two $`t`$-values as $`t=2i+\alpha,\ t'=2j+\beta`$, where $`i,j`$ are the heights and $`\alpha,\beta\in\{0,1\}`$. Then
```math
 tt'(t+t'-2)=\beta t(t-1)+\alpha t'(t'-1)+2j t(t-1)+2i t'(t'-1).
```
The last two terms sum to at least $`8ij`$. When summing the first two over words, subtract $`8\cdot7=56`$ for the omitted $`c`$.
Combine (3) at 42 (upper bound $`-136+8B_3`$) with (2). The resulting score bound is
```math
 \sum_{y\ne0,i}\big[t_{y,i}^3+3\,1_{\{q(y+e)=0\}}t_{y,i}(t_{y,i}-1)\big]\le5877-48(v_e-5)-C_R. \tag{24}
```
The root linear corrections vanish here since $`q(e)=1`$. Only the quotient position of one high word is distinguished.

For an allowed four-height partition $`\mathcal T`$ at $`y`$, write $`\nu_k(\mathcal T)`$ for the number of pairings with smaller pair sum $`k=\min(j,v-j)`$. Pairing one distinguished entry with each of the other three counts the three pairings once each.
No assignment of the pairings to groups is needed. Write $`\sigma_y(\mathcal T)`$ for the partition's contribution to the cubic score, and $`Q`$ for the applicable upper bound. Two partitions can have the same histogram and different scores.
For a single group's allowed $`j`$, use $`A_j=4j-2v,\ K_1(A_j)=A_j,\ K_2(A_j)=(A_j^2-n)/2`$. For each degree $`d\in\{1,2\}`$ and frequency $`p`$, the Fourier sum of $`K_d`$ over the whole space lies in $`[0,M_{dp}]`$.
For $`d=1`$ the upper bound is 64. For $`d=2`$ it is zero at $`p=0`$ and $`64\lfloor n/2\rfloor`$ elsewhere: $`K_2`$ is the character sum of distinct unordered pairs of phases, and pairs with the same sum are disjoint.
At the origin $`o_1=n,\ o_2=\binom n2`$, with the phase sign convention of (15).

For rational multipliers $`H_{\xi dp},\pi_{yk}`$ of either sign and $`\lambda\ge0`$, the total cost is at least
```math
\begin{split}
 &-\lambda Q+\sum_{\xi,d,p}\left(o_dH_{\xi dp}-M_{dp}\max(H_{\xi dp},0)\right)\\
 &+\sum_{y\ne0,\xi}\min_j\left[j(v-j)+\pi_{y,\min(j,v-j)}
             +\sum_{d,p}H_{\xi dp}\chi_p(y)K_d(4j-2v)\right]\\
 &-\sum_{y\ne0}\max_{\mathcal T}\left[\sum_k \nu_k(\mathcal T)\pi_{yk}-\lambda \sigma_y(\mathcal T)\right].
\end{split} \tag{25}
```
Indeed the realized three prices sum to the realized histogram price. Substitute the score and Fourier bounds; replacing realized choices by individual extrema only weakens the inequality.
Certificate denominators for this joint bound are $`2^{23}`$. The following figures are recomputed from `checks5/large_scalar.py`, `checks5/joint_cost.py` and the three `large_*_certificates.json` files.
In a grouped row the order is the order of its description.

|Models at fifteen|Lower bounds, budget 96|
|---|---|
|24, odd-block rows 1 to 4 of the label table|408245571/4194304, 98, 98, 98|
|24, even blocks, zero, one or two nonzero coefficients|104, 104, 104|
|28, rank four, $`\ell`$ of weight one or two|98, 98|
|28, rank five, nonsingular $`s`$, check size one or three|100, 100|
|28, rank five, singular $`s`$, inside $`u`$, opposite, adjacent (8,12), outside endpoint, nonendpoint|120, 100, 98, 100, 98, 290/3|

|Models at thirteen, $`s\ne0`$|Lower bounds, budget 90|
|---|---|
|24, injective $`s=t_1,t_2`$, triple label, noninjective|92, 92, 272/3, 102|
|28, rank four, singular $`s\in K,\ s\notin K`$, nonsingular $`s`$|126, –, 106|
|28, rank five, nonsingular $`s`$, check size one or three|98, 98|
|28, rank five, singular $`s`$, kernel, opposite, adjacent (10,6), outside endpoint, nonendpoint|126, 298/3, –, 286/3, –, –|

These inequalities exclude fifteen and thirteen with nonzero sum. Their inputs are the proved auxiliary representations, local scalar quadratic restrictions, and integer partitions; the rational certificates price those restrictions separately.

## 18. Thirteen marks with zero sum and completion of the proof

Here $`v=a-6+2q`$ is even. Set $`D=v/2`$ at nonzero points and $`D(0)=0`$. The first two moments used in Section 12 give $`\sum D=55,\ \sum D^2=75,\ \sum\binom D2=10`$: use $`\sum a=416,\ \sum a^2=2912,\ \sum aq=208,\ \sum q=36`$ off zero.
For $`g=a/2+q-3\bmod2,\ A=\{g=1\}`$, we have $`g(0)=1`$ and
```math
 D=1_A-1_{\{0\}}+2b,\qquad w_D(p)=24+4q(p)+8\,1_Z(p)\quad(p\ne0). \tag{26}
```
Indeed the nontrivial Fourier coefficients are $`3-16\,1_Z+4(-1)^q`$. By (20) and $`B_0=(56-|A|)/2`$, the only $`(|A|,B_0)`$ are $`(36,10),(40,8),(48,4)`$.
For 48 the complement is an affine codimension-two space and $`8\mid w_A`$; (26) gives $`q=w_b/2\bmod2`$, whereas an even evaluation on at most four positions has polar rank at most two.

**Auxiliary weight 36.** By (20) the ten auxiliary points are distinct and disjoint from $`A`$. For $`p\ne0`$, $`w_A=16+4Q^*`$, hence $`w_b=4+2(q-Q^*)+4\,1_Z`$. The evaluation is injective and even; since selected points are singular, its weights are at most eight. Adjoin the full word to its image to obtain $`M`$ of dimension seven with $`M/\langle\mathbf1\rangle=V`$. Of its three checks, one is parity and two give two-bit labels. Every same-label pair gives a word in $`M`$; its representative in the image has weight two or eight, hence $`q=0`$. On the even space of one block $`q`$ vanishes, by taking a star basis of pairs and their pairwise sums. This space injects into the quotient (the checks have rank three); Witt index two therefore bounds each multiplicity by three. The multiplicities sum to ten and have the same parity because $`\mathbf1\in M`$. Thus they are $`1,3,3,3`$.

Choose the representative zero on the singleton. Then $`V=U_1\oplus U_2\oplus U_3`$, three totally singular planes represented by even triples.
The actual evaluations are these representatives complemented according to a linear functional $`\theta`$.
If $`N(x)`$ counts nonzero plane components, $`q_b=N+\theta\bmod2`$, so $`Q^*=Q_0+\theta,\ Q_0=q+N\bmod2`$.
In the dual bit coordinates put $`\mathcal P=\{0\}\cup\bigcup_i(U_i^*\setminus\{0\})`$; the ten auxiliary coordinates are $`\theta+\mathcal P`$.
Identify $`y\in V`$ with its character $`\alpha=B(y,\cdot)`$. Transforming and inverting yields
```math
 \widehat{(-1)^g}(x)=-8(-1)^{Q^*(x)},\qquad
 \widehat{(-1)^{Q_0}}(\alpha+\theta)=-8(-1)^{g(y)}. \tag{27}
```
Since $`b\cap A=\varnothing`$, the transform of $`(-1)^{Q_0}`$ is $`-8`$ throughout $`\mathcal P`$. Thus $`Q_0`$ is nondegenerate elliptic and its normalized dual vanishes on the three dual planes.
By completing the square the dual polar matrix is $`M_0^{-1}`$ for $`M_0`$ the polar matrix of $`Q_0`$.
Its diagonal plane blocks are zero. In $`M_0`$ the corresponding diagonal blocks are the standard alternating matrix $`J`$, from $`N`$.
For each off-diagonal $`B_{ij}`$ the four-coordinate restriction is degenerate: the annihilator of the omitted dual plane contains its own two-dimensional perpendicular since that dual plane is isotropic for the inverse.
The restriction's Pfaffian is $`1+\det B_{ij}`$, hence each cross block is invertible. Changing plane bases gives
```math
 q(x,y,z)=J(x,y)+J(x,z)+J(y,Lz)=J(x+Lz,y+z)+J(Lz,z).
```
The last plane must be anisotropic, so $`L`$ has no fixed nonzero point. Its two possible three-cycles are conjugate. This determines $`q,Q_0,\mathcal P`$ independently of $`\theta`$.

Let $`A_*=\{\alpha:\widehat{(-1)^{Q_0}}(\alpha)=8\}`$. In the translated dual coordinates $`\alpha+\theta`$, (27) sends $`A,b`$ to $`A_*,\mathcal P`$, disjoint of sizes 36,10.
Off the exceptional origin, $`v`$ is two on $`A_*`$, four on $`\mathcal P`$, zero elsewhere. The origin lies in $`A_*`$.
Write $`\varphi_\xi`$ for the scalar quadratic of group $`\xi`$. It remains quadratic in affine coordinates, vanishes outside $`A_*\cup \mathcal P`$, and its cost is at least $`\sum_{A_*}\varphi_\xi+3\sum_{\mathcal P}\varphi_\xi-\beta_\xi`$, with $`\beta_\xi=1,1,0`$ for $`n=16,16,12`$; at the origin both length-16 bits equal one.
Let $`a_*,e_*`$ count positions where a zero-sum triple of bits is nonzero, on the respective sets.
At $`v=2`$ such a triple costs two. At $`v=4`$ a single four is forbidden by (7) (even for $`q=1,\ 26+8-36<0`$).
Three zero bits then cost at least eight; a nonzero triple costs at least six even allowing $`3+1`$.
The total is at least $`2(a_*-1)+80-2e_*`$. Row reduction gives 16 quadratic functions satisfying the support condition; individual budgets leave 3 and 14 for sizes 16 and 12.
Requiring the two length-16 forms to take one together somewhere on $`A_*`$ gives minimum 94, exceeding 90.
The test does not choose $`\theta`$ or the unknown origin.

**Auxiliary weight 40.** Now $`b`$ has eight distinct points, exactly one in $`A`$. The indicator of $`A'=V\setminus A`$ vanishes at zero and has weight 24. Formula (22) gives $`w_{A'}=12`$ off $`L`$ and $`16-8Q_L`$ on $`L\setminus\{0\}`$, with $`Q_L`$ hyperbolic. Since $`w_A=32-w_{A'}`$ off zero, (26) gives
```math
 w_b=(w_{A'}-8)/2+2q+4\,1_Z,\qquad q_b=q+1_{V\setminus L}. \tag{28}
```
Off $`L,\ w_b\ge2`$; injectivity follows as in Section 16. Even blocks would have a nonsingular full word outside $`L`$ where weight must be four.
In the odd-block label table, $`\Omega=\{Q_L=1\}`$ contains every two in $`L`$, no six, and otherwise fours.
In its six rows the seven coordinates belonging to $`A'`$ occur twice each; the other occurs four times if active, zero otherwise, by the same Fourier inversion.
Thus $`t=1,0`$ give respectively total weights 14,18 with five or three twos.

For $`t=1`$, the three edges on the free positions make one zero-sum triple; the two fixed pairs and their sum make the other.
This specifies one model for each of the first two label rows. For $`t=0`$ and three disjoint pairs $`t_1,t_2,t_3`$, one triple consists of two pairs and their sum.
In the other, the two zero-labelled coordinates are active and occur in both fours. The parity relations of Section 16 force those fours to use one position in each of $`t_1,t_2`$ besides the two zero labels.
Their sum is $`t_1`$ or $`t_2`$, as they split one pair and share one position of the other. Pair permutations give two models.
For the triple label its three edges constitute one triple. The other three fours use the five outside positions and just one triple-label position, since only the exceptional coordinate can be shared by the two triples.
These six positions comprise two each of $`a,b,c`$; each four uses labels evenly and is the sum of two label pairs.
The three choices give a single model.

In these five fixed models (28) gives $`8\,1_Z=2w_b-w_{A'}+8-4q`$, hence $`v`$. In each, 32 scalar quadratics pass the zero conditions; individual budgets retain 15 and 16 at lengths 16 and 12.
For the 225 ordered pairs of length-16 candidates, the third form is their sum; the pointwise cost using unordered partitions gives minimum 102 in each model.
The checker `checks5/thirteen_zero.py` derives the individual budgets 27 and 36 from (14) and compares the total with 90.
Thus thirteen is excluded also for $`s=0`$.

**Conclusion of Theorem 1.** Sections 10–18 exhaust $`\delta=112`$; Sections 1–9 exclude the other quadratic forms. Normalization applies to an arbitrary binary linear code of the stated length and dimension. Padding shorter codes with zero coordinates gives $`n_2(8,26)\ge58`$. For the reverse inequality `construction.py` evaluates the 255 nonzero messages of a single length-58 construction. The counts at weights $`26,28,30,32,34,36,38,48`$ are respectively $`87,74,19,46,13,6,9,1`$. Thus its dimension is eight and its minimum weight 26, proving equality.

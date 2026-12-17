# The smallest collection of evidence and release tests

An auditor knows that two buses are due on the full record. Three documents could each support a claim and two acts could release one. The auditor wants to determine how the supporting documents are paired with the powers of release. Each test starts afresh and returns the **number** of buses due on a chosen record after chosen releases.

Thirteen further tests suffice, and no smaller list fixed in advance works in every case. [Adaptive testing](#choosing-the-next-test-from-earlier-answers) reduces the worst case to nine.

| Releases exercised | Records to admit | Tests |
|---|---|---|
| None | Each single document and each pair | 6 |
| First alone | Each single document | 3 |
| Second alone | Each single document | 3 |
| Both | All three documents together | 1 |

In particular the full record with just the first release is unnecessary. Change the known total from two to three and both single-release tests on the full record become necessary in a shortest list. The [earlier bound on the size of joint tests](identification.md#bounds-on-the-size-of-joint-tests) gives the same size limit for both totals.

## What counts as a test

Use [chapter 3](../theory/recovery.md#identification-by-withdrawal-of-evidence) with finite nonempty item set $I$, release acts $\Lambda$, and nonnegative integer demand $x_{G,L}$ for each pair of nonempty alternative grounds $G\subseteq I$ and release profile $L\subseteq\Lambda$. Each item in $G$ suffices on its own. Any release in $L$ removes the claim. With exclusive credit the answer is

$$
n(B,W)=\sum_{G\cap B\ne\varnothing,\ L\cap W=\varnothing}x_{G,L}.
$$

We count one exact threshold as one test, even if obtaining it takes several yes-or-no budget questions. The total $m=n(I,\varnothing)$ is given. First choose a single collection of tests before seeing their answers. Later we allow the next question to depend on earlier answers. We seek the individual demands $x_{G,L}$, which is equivalent to predicting all other answers by [subset inversion](../Normative/Withdrawals.lean). With no releases this is the weighted [coverage function](https://epubs.siam.org/doi/10.1137/140964072) model. [Chakrabarty and Huang, §2](https://arxiv.org/pdf/1205.1587) also study reconstruction by successive queries. Here the total bounds integer multiplicities.

## Exact minimum for unrestricted profiles

Allow every pair $(G,L)$. When $m=0$ no tests are needed. Otherwise let $t$ be the least integer with $m<2^t$ and put $i=|I|$.

**Theorem.** The following collection is the unique minimum up to ordering. For each $W$ of size $w\le t$ put $s=t-w$.

1. Use every nonempty **proper** record $B\subsetneq I$ with $|B|\le s$.
2. For $w>0$ also use the **full** record exactly when
   $$m\ \ge\ 2^{w-1}\bigl(2^{\min(i,s+1)}-1\bigr).$$

No larger release sets are needed. The minimum number is obtained by summing the indicated numbers of records over the release sets. The formula also applies when $I$ has just one item, in which case only the second rule contributes.

### How much disagreement can stay hidden?

Write $u_G$ for signed integer differences on nonempty ground sets and $a_u(B)=\sum_{G\cap B\ne\varnothing}u_G$. Suppose $a_u(B)=0$ for $|B|\le s$. Then the sums $b_u(T)=\sum_{G\supseteq T}u_G$ vanish on all **nonempty** $T$ of size at most $s$. Indeed inclusion-exclusion expresses the hit count as the alternating sum of these containment counts on nonempty subsets of $B$. Solve in increasing order of size.

If $u\ne 0$, choose a smallest nonempty $T$ with $b_u(T)\ne 0$. Such a set exists by descending subtraction, and $j=|T|\ge s+1$. Group $u$ by the intersection $G\cap T$. For each nonempty $R\subseteq T$ the sum in group $R$ is $(-1)^{j-|R|}b_u(T)$ by the same subtraction. If the total of $u$ is zero, this holds also for $R=\varnothing$. Therefore

$$
\sum_G |u_G|\ \ge\
\begin{cases}
2^{s+1} & \text{if the total is zero},\\
2^{s+1}-1 & \text{without a total constraint}.
\end{cases}
$$

When $s\ge i$ there is no nonzero difference. The zero-total bound is the [trade bound](https://arxiv.org/pdf/1810.02296#page=6) in signed notation. Losing the empty group in the other bound explains the particular threshold in rule 2.

### Sufficiency

Compare two accounts of total $m$ agreeing on the proposed tests. For each $W$ let $u_G(W)$ be the difference of their demands with grounds $G$ surviving $W$, summed over release profiles. We prove $u(W)=0$ in increasing order of $w$. For $W=\varnothing$ its total is zero and its absolute sum is at most $2m<2^{t+1}$. The first bound gives the conclusion, using the given total when the small records include $I$.

For $w>0$, fix $G$ and group the differences by $L\cap W$. For a proper subset $V$ of $W$, survival of $V$ sums the groups indexed by subsets of $W\setminus V$, giving zero by induction. The group at $\varnothing$ is $u_G(W)$. Subtraction therefore gives $(-1)^{|R|}u_G(W)$ at every $R\subseteq W$. Summing absolute values yields

$$
2^w\sum_G |u_G(W)|\le 2m .
$$

For $w>t$ the right side is smaller than $2^w$. Otherwise use $s=t-w$. If $s\ge i$, rule 2 includes $I$ and we know all hit counts. For $s<i$ the small hit counts vanish. With the full record the total vanishes too, and $2m/2^w<2^{s+1}$. Without the full record rule 2 gives $2m/2^w<2^{s+1}-1$. In either case the corresponding bound forces equality. Knowing every $u(W)=0$ recovers the pairs by release inversion, separately for each $G$.

### Necessity and uniqueness

A signed difference with total zero and positive mass at most $m$ describes two admissible accounts. Use its positive and negative parts, then pad both identically to $m$. The following differences isolate particular tests.

**Isolating a release set.** For fixed $W$, use coefficients $(-1)^{|R|}$ on profiles $(\Lambda\setminus W)\cup R$ for $R\subseteq W$. The sum surviving a release set $V$ is one if $V=W$ and zero otherwise. Releasing outside $W$ removes everything. For $V\subsetneq W$ toggle a coordinate of $W\setminus V$ to cancel the surviving terms. For $W=\varnothing$ this gives one profile.

**Isolating a proper record.** For nonempty proper $B$ use coefficients $(-1)^{|R|}$ on grounds $(I\setminus B)\cup R$, $R\subseteq B$. They sum to zero. The hit count is minus one at $B$ and zero elsewhere, by subtracting the same disjointness calculation from that total. Multiply these coefficients by the release coefficients above to form a difference on pairs. Its positive mass is $2^{|B|+w-1}$. This fits the budget exactly when $|B|+w\le t$. Thus **every** test in rule 1 is indispensable, regardless of what other tests are used.

**Forcing an additional record.** Fix $w>0$ satisfying rule 2 and choose any $D\subseteq I$ of size $k=\min(i,s+1)$. Use coefficients $(-1)^{|G|+1}$ on nonempty $G\subseteq D$. Their hit count is one on records containing $D$ and zero otherwise. Multiply by the release coefficients. Now the release side balances the totals and the positive mass is $2^{w-1}(2^k-1)$, within budget. A sufficient design must therefore use at this particular $W$ a record containing $D$. No test in rule 1 does so. One extra test suffices, and a single test working for **every** such $D$ must contain their union $I$. This gives both minimality and uniqueness. $\square$

[Lean proves uniqueness](../Normative/TestDesign.lean) in `Release.Design.unique_minimum` for nonnegative integral tables, including zero demand. The definition compares twice the budget with the absolute mass of each trade. Theorems `small_iff` and `extra_iff` translate those comparisons to the two rules above. The [shared counting lemma](../Normative/Trade.lean) proves both bounds by splitting the table on one item at a time.

[Small exhaustive checks](test_observations.py) enumerate all accounts, find every shortest collection independently by hitting the differences, then compare with the formula. Run `python3 research/test_observations.py` from the repository root.

## Choosing the next test from earlier answers

In the [opening example](#the-smallest-collection-of-evidence-and-release-tests), the auditor can cut the worst case from thirteen tests to **nine** by choosing questions as the answers arrive. The idea is to recover the release profiles first. The auditor can then calculate the full-record answer to any release question for free.

Write $i=|I|\ge 1$, $r=|\Lambda|$, $d=i+r$ and $N=(2^i-1)2^r$ for the number of possible claim types. Let $A(i,r,m)$ denote the optimal worst-case number of adaptive tests with known total $m$. For $m>0$,

$$
\left\lceil\log_{m+1}\binom{N+m-1}{m}\right\rceil
\le A(i,r,m) \le
\sum_{p=0}^{d-2}\min(m,2^p)+\min\bigl(m,(2^{i-1}-1)2^r\bigr).
$$

The lower bound counts multisets of $m$ types. Each test has at most $m+1$ answers. At zero demand the cost is zero.

**Splitting one coordinate.** Give each unit the [binary description](identification.md#bounds-on-the-size-of-joint-tests) consisting first of releases it survives and then of items that do not support it. Suppose the multiplicities of the occupied prefixes of length $p$ are known. Initially the empty prefix has multiplicity $m$. Regard a prefix $S$ as its set of ones. Let $z(S)$ be the number of its copies with next bit one.

For each occupied $S$, request the number $c(S)$ of units having ones at all positions of $S$ and at the next position. Zeros of $S$ impose no condition in this request. Thus

$$
c(S)=\sum_{T\supseteq S}z(T).
$$

Subtract already recovered strict supersets in decreasing order of size. This is the [subset inversion](../Normative/Release.lean) on just the occupied prefixes. Split each multiplicity using $z(S)$ and its remainder. One round recovers every prefix of length $p+1$.

Each request costs at most one permitted test. Let $W$ and $B$ be the requested release and item positions, including the new position.

* During the release rounds use $n(I,W)$.
* During the item rounds use $n(I,W)-n(B,W)$. Compute the first term from the release profiles already known. If $B=I$ the answer is zero because every unit has a supporting item.

There are at most $\min(m,2^p)$ occupied prefixes. In the last round every prefix with all previous item bits one is free, leaving at most $(2^{i-1}-1)2^r$ possible paid requests. This proves the upper bound. For fixed positive $m$ it is linear in $d$, and the counting bound gives the same order as $d$ grows. The [fixed design](#exact-minimum-for-unrestricted-profiles) has order $d^t$ for fixed $m$. Indeed if $i\ge d/2$, take the proper records of size $t$ for large $d$. Otherwise take the full record at every release set of size $t$. The two rules also give the matching upper order.

**Why nine is optimal in the example.** The upper bound gives $1+2+2+2+2=9$. For the lower bound we used [exhaustive search](test_observations.py). There are 28 types and 406 unordered pairs with repetition. A set of candidates can be identified in $k$ tests if it has at most one member or, for $k>0$, some question splits it into answer classes each identifiable in $k-1$ tests. At depth eight the initial set fails this recursion. The search tries all informative questions and discards branches too large for the remaining number of leaves. A separate check runs the prefix strategy on all 406 accounts. Run `python3 research/test_observations.py` to repeat both checks.

**When adaptivity saves nothing.** If $m\ge\lfloor N/2\rfloor$, then $A(i,r,m)=N-1$. The key is to force all the questions along the path of **one** account. Merely finding a different hard pair for each test would only prove a lower bound for fixed lists.

Use one copy of every type with $|G|+|L|$ even. This takes $\lfloor N/2\rfloor$ units, by toggling a release when one exists and omitting the empty ground set when there are no releases. Pad arbitrarily to $m$. For each nonempty record and release set other than the supplied total, use the [isolating difference](#necessity-and-uniqueness) for that test. For a proper record take the product of its two isolating factors. For the full record use $D=I$ in the additional-record construction, which then hits only the full record at the specified nonempty release set.

Every nonzero coefficient is $1$ or $-1$, with sign determined up to an overall reversal by $|G|+|L|$ modulo two. Orient the difference to subtract only from even types. The resulting account is nonnegative, has the same total and differs on precisely the chosen test. Thus every one of the $N-1$ tests must occur on the original account's path. All of them together suffice by inversion. The [parity check](test_observations.py) constructs the neighboring accounts explicitly for small examples.

## A specified family of claims

Suppose only $r>0$ distinct pairs $(G,L)$ are allowed. Each test is a binary row on these columns. The following tests also work for any restricted list of admissible experiments.

**Known total.** For every nonzero signed integer vector $z$ on the allowed columns with $\sum z=0$ and $\sum |z|\le 2m$, form the set of rows $a$ with $a z\ne0$. A design works iff it meets every such set. Necessity uses padding as above. Sufficiency uses the difference of any two indistinguishable accounts. Delete redundant supersets and find a minimum hitting set. An empty constraint means that no design works. For a finite family of complete candidate accounts, use just their actual pairwise differences. This also allows additional restrictions, such as at most one copy of a specified claim.

**Unbounded demand.** If the design must work at every total and the total is always supplied, append the all-ones row for free. The criterion is full column rank over the rationals. A rational dependence scales to a nonzero signed integer difference of total zero, and conversely such a difference witnesses rank failure. If all experiments are available, [inversion](../theory/recovery.md#identification-by-withdrawal-of-evidence) gives full rank on the entire table and hence on any subset of columns. Extend the free row to a row basis. Exactly $r-1$ further tests are necessary and sufficient. Without a supplied total and with unbounded demand, use $r$ rows and split a dependence into its two parts without requiring equal totals.

The two answers can differ even for four types. Take grounds $\lbrace a\rbrace,\lbrace b\rbrace,\lbrace a,b\rbrace,\lbrace c\rbrace$ and no releases. For total one, the two records $\lbrace a\rbrace,\lbrace b\rbrace$ give four distinct answer pairs. At total two the first two types together give the same pair of answers as the last two together. Three tests work at all totals.

**Choice of questions.** To predict a specified subset of the answers, impose constraints only for pairs of accounts differing on one of those answers. To choose each test after seeing earlier answers, use the finite family of remaining accounts as the state. Stop when the target is constant there. Otherwise minimize, over tests splitting the family, one plus the largest remaining depth over nonempty answer classes. This recursion follows by considering the first test of any successful strategy. It implements [adaptive inquiry](inquiry.md#information-obtainable-by-inquiry). The minimum collection theorem concerns a fixed list.

[Claim recovery](../theory/recovery.md) · [Ordered records](identification.md) · [Research index](README.md)

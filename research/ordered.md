# When fractional claims suffice on ordered records

Suppose a calculation reconstructs a table of integer observations by giving half a unit to each of several patterns of evidence. Can the table be explained by **whole** claims, each with one pattern? We want the answer for a fixed order and list of comparisons, regardless of the total number of claims.

For example, three unrelated records are compared with each member of a three-record chain. The resulting graph contains a forbidden minor for the [unordered problem](identification.md#the-exact-graph-criterion-for-incomparable-records). The order makes every fractionally feasible table in this example realizable with whole claims. The reason is that separate explanations can be matched on the chain.

## A finite criterion with no bound on the data

Use one release profile. Let $P$ be the finite poset of interior records, excluding the empty and full records. Keep one comparison on each requested incomparable pair, with a chosen direction. Check repetitions, reversals and inclusions by the [count identities](identification.md#a-joint-test-for-any-collection-of-losses). Write $E$ for the remaining edges. Say that a design **admits rounding** if every fractionally feasible integral table has a whole-claim explanation with the same observations. The individual fractional weights need not be rounded to their nearest integers.

For each upper set $U\subseteq P$, including the empty one, form the column

```math
a_U=(1,\ (\mathbf 1_{x\in U})_{x\in P},\ (\mathbf 1_{x\in U,\ y\notin U})_{xy\in E}).
```

This describes one claim, always present at the full record and absent at the empty record. Its coordinates are total, counts and directed losses. Fractional explanations are nonnegative linear combinations of columns. Whole explanations are sums with nonnegative integer coefficients.

**Finite obstruction theorem.** Put $d=|P|+|E|$. The design admits rounding iff it admits rounding for all totals

$$
3\le n\le d-1 .
$$

This is an exact, potentially expensive criterion depending on the order and edges alone. For each indicated total, list the sums of $n$ columns with repetition. For each other vector in $\lbrace n\rbrace\times\lbrace 0,\ldots,n\rbrace^d$, test feasibility with nonnegative rational coefficients. The first feasible one certifies failure. Linear independence below also shows why rational coefficients suffice. An empty interval needs no search.

**Upper bound.** If there is a counterexample choose one with least total $n$. Express it as a nonnegative combination of linearly independent columns. To see why this is possible, start with positive coefficients on the support. A dependence has both signs by the leading ones. Subtract a multiple of it until a coefficient first vanishes and repeat. The independent system has rational solutions for integral right sides.

Every remaining coefficient is strictly less than one. Otherwise subtract one copy of that column. The smaller integral table must have a whole explanation, and putting the copy back gives one here. Hence $n<k\le d+1$ where $k$ is the support size. If $n=k-1$, replacing every coefficient $\alpha$ by $1-\alpha$ gives an integral **strictly positive convex combination** of $k$ distinct binary columns. A coordinate where two columns differ would have to lie strictly between zero and one. This excludes $n=k-1$, giving the upper bound. This binary argument is related to the degree bound in [Bruns, Gubeladze and Trung, Corollary 1.3.4](https://page.mi.fu-berlin.de/lapinou/lehre/bgt.pdf#page=11).

**Lower bound.** Totals zero and one are immediate. For two, take any pattern with positive weight. At every record with count one give the second claim the opposite bit. At constant records keep the common bit. On a compared or inclusion pair with two count-one endpoints the bits must be equal throughout the support or opposite throughout it. Indeed the count of joint ones is integral and either zero or one. The second pattern respects the same relation, including equality on inclusions. Constant endpoints impose only the given counts. Thus the two patterns give a whole explanation. $\square$

[Lean checks the finite criterion](../Normative/Rounding.lean) in `Rounding.finite_test`. The proof of the upper bound works for any binary columns. The proof for total two tracks all four cells of a pair table after subtracting one pattern. Theorem `rational_iff` justifies testing rational feasibility even if the original weights are real.

## A separator that preserves the answer in both directions

The finite test can be applied to smaller pieces. The important question is what the two pieces must agree on to [combine their explanations](interfaces.md#conditions-for-independent-descriptions).

**Which observations identify the pattern counts?** On a set of records $S$ the total, counts and specified losses determine the multiplicity of every upper set for every dataset precisely when

1. no three members of $S$ are pairwise incomparable, and
2. every incomparable pair in $S$ is compared.

Indeed, for any upper set $D\subseteq S$ ask for the mass of patterns containing $D$. It suffices to require presence at the minimal members of $D$. An empty requirement gives the total, a singleton gives its count, and a pair gives its joint count by subtracting loss. Under the two conditions these exhaust the possibilities. Subtract strict supersets in decreasing order to recover the pattern masses. Integral data give integral masses, even for a fractional explanation.

Conversely all these containment questions together are linearly independent by that triangular inversion. Total, counts and specified pair intersections are just the questions for the upper sets generated by the empty set, singletons and specified incomparable pairs. Each missed pair or triple of incomparable elements leaves out a question, since minimal generators are unique. A nonzero rational kernel vector can be scaled to integers and split into its two signs to give distinct explanations. This is the [rank test for observations](observations.md#a-specified-family-of-claims).

**Decomposition theorem.** Write $P=A\cup B$ with overlap $S$. Assume each comparison edge and each immediate inclusion lies wholly in $A$ or wholly in $B$. Use the induced orders and comparisons. If $S$ meets the two conditions, the whole design admits rounding iff both pieces do.

* Given a fractional explanation, solve both integral subproblems. The recovered multiplicities on $S$ coincide. Pair the unit claims by their entire pattern on $S$. Each combined claim respects every immediate inclusion and every requested comparison is counted in its own piece.
* Conversely take a fractional counterexample on $A$. Extend each pattern on $S$ to $B$ by upward closure in $B$. This agrees on $S$ and depends only on the pattern there. All new observations are integral because their pattern masses on $S$ are integral. The combined rows respect the full order by the hypothesis on immediate inclusions. Any whole solution would restrict to one on $A$, a contradiction. Interchange the pieces for the other direction.

This is the row-matching argument of [Sullivant, Lemma 2.4](https://arxiv.org/pdf/0906.1784#page=5) with order restrictions allowing a larger overlap. In particular **any chain** works, however long it is. The two conditions characterize the ability to identify all pattern counts on the overlap. A particular design may admit rounding without that identification.

**Example.** Let $S$ be a chain of three records, and add three unrelated records, each compared with every member of $S$ and with no others. The comparison graph contains $K_{3,3}$, hence a $K_4$ minor by contracting two disjoint edges. Split into three pieces sharing $S$, each with just one extra record. Each piece has width two and all its incomparable pairs are compared. Pattern recovery gives integral masses on each piece. The theorem glues them, despite the minor.

## Why three claims already matter

At total three an integral feasibility problem with a fractional solution has a simple description. Ignore constant records. Mark the **exceptional** claim at each record, the sole member at count one or the sole missing member at count two. On every comparison and immediate inclusion the joint count of the two exceptional events is integral, hence either zero or one. Obtain it from the two-column table by flipping the columns of count two. A value of one requires equal exceptions, zero requires distinct ones. Merge equalities and draw edges for required differences.

A whole explanation now exists iff the resulting graph can be colored with three colors. One direction uses the three claim names as colors. In the other, assign the exceptional claim by color and restore the flipped columns. Each two-column table is determined by its margins and exceptional intersection, so all the prescribed losses and inclusions hold. The fractional witness guarantees consistency of the constant columns.

For a counterexample take fifteen incomparable records, indexed by pairs from six labels. Give each count one. Between disjoint pairs require loss one. For each label put weight $1/2$ on the pattern of all pairs containing it. Total weight is three, each pair receives one and disjoint pairs never appear together.

In a coloring, each color class must consist of mutually intersecting pairs. Such a family either shares a label or lies in a triangle. Indeed given $ab,ac$, a pair avoiding $a$ must be $bc$, after which no outside pair meets all three. A color class thus has size at most five, with equality only for the five pairs through one label. To cover fifteen pairs with three colors all classes must have size five. Two such classes already overlap. This proves that the lower cutoff of three cannot be raised in general.

The finite test decides each given order and comparison graph. A structural classification comparable to the [minor criterion for incomparable records](identification.md#the-exact-graph-criterion-for-incomparable-records) would explain which designs pass without enumerating integral data. That question remains open here.

[Bounds on ordered records](identification.md#bounds-for-ordered-records) · [Research index](README.md)

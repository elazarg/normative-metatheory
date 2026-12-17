# Behavior, social reproduction and power

A forecast concerns what happens among cases with a given record. A causal theory also compares changes to the process generating those cases. Here are three models with that structure. Each can be matched to normative data by sharing situations, people and acts.

## Causal explanations of official decisions

Take finite background states $u$ with probabilities $\mu(u)$, a record $I=g(u)$ and a disposition $Y=f(I,u)$. A predictive account observes the joint law of $I,Y$. An [intervention](https://plato.stanford.edu/entries/causation-mani/) fixing $I=i$ replaces the first equation and retains the background law. For observed $i$,

$$
\Pr(Y=y\mid I=i)=
\frac{\sum_{u:g(u)=i}\mu(u)[f(i,u)=y]}{\sum_{u:g(u)=i}\mu(u)},
\qquad
\Pr(Y=y\mid\mathrm{do}(I=i))=\sum_u\mu(u)[f(i,u)=y].
$$

These coincide whenever the potential response $f(i,u)$ is independent of the event $g(u)=i$. Independence of the whole response vector from the record suffices for every $i$.

**Separation.** Take a fair bit $u$ and $I=u$. Compare $f(i,u)=i$ with $f(i,u)=u$. The record predicts every decision perfectly in both. Replacing the record changes behavior only in the first. Keep identical rulings available and identical [precedent and guidance](adjudication.md) in both. A question about the causal influence of doctrinal materials, of interest in [legal realism](https://plato.stanford.edu/entries/lawphil-naturalism/), is therefore independent of the accuracy of the forecast and of the normative assessment. The counterfactual requires specifying a way to vary the record while leaving the response mechanism intact.

## Matching outcomes across interventions

Even complete lists of possible outcomes **under** two interventions need not determine whether switching acts ever helps. A [response table](https://doi.org/10.1214/09-SS057) fixes a common background $s$ and gives $Y(s,x)$ under each act $x$. For two distinct acts $a,b$ write

$$
P=\operatorname{range}Y(\cdot,a),\qquad Q=\operatorname{range}Y(\cdot,b),\qquad
R=\lbrace (Y(s,a),Y(s,b))\mid s\in S\rbrace.
$$

Assume $P,Q$ are nonempty. Suppose we know only these ranges, with no restriction on the number or frequency of background cases. The possible matchings $R$ are exactly the relations in $P\times Q$ with projections $P,Q$. Indeed, take each pair of any such relation as one background case and use its coordinates as responses. This construction would need revision with a fixed number of cases, known frequencies, or additional structural equations.

Let $H(u,v)$ describe a change of interest. We ask whether **some case** exhibits it.

| Conclusion | Exact test |
|---|---|
| Possible under some matching | At least one entry of $P\times Q$ satisfies $H$ |
| Forced under every matching | A whole row or a whole column satisfies $H$ |

For possibility take the entire rectangle. Every matching must meet every row and column, which proves sufficiency in the second line. If no row or column is full of entries satisfying $H$, take all entries *outside* $H$. They still cover both projections.

**Prevention.** Take $H(u,v)$ to mean $u\notin G$ and $v\in G$. A rescue is possible if $a$ can fail and $b$ can succeed. Given these two conditions, some rescue is forced precisely when $a$ always fails or $b$ always succeeds. If both can give both outcomes, one matching pairs success with success and failure with failure. Another reverses the pairs. The [gate example](../theory/responsibility.md#the-decision-at-noon) realizes both. Even a forced rescue somewhere need not identify the person helped in the actual case.

This is a question about possible pairs. [Tian and Pearl](https://ftp.cs.ucla.edu/pub/stat_ser/R271-A.pdf) study the corresponding probabilities of causation with distributional data. We do not assume that arbitrary matchings preserve those data.

**Fixing an act and fixing a policy.** If a check changes information alone, $Y_q(s,x)$ is the same under every check $q$ at fixed final act $x$. With a fixed response rule $\pi$, the outcome after a deterministic report $i_q(s)$ is $Y_q(s,\pi(i_q(s)))$. That outcome can change. With uncertain reports one needs a model of shared disturbances to pair particular replies across interventions. For a [guarantee over all replies](communication.md#an-observed-response) no such pairing is required.

[Lean comparison of matchings](../Normative/Causality.lean) · [Two response rules](../Normative/Dispatch.lean)

## Contribution to a collective decision

An [organization](organizations.md#from-a-profile-to-a-single-act) needs $r$ of $n$ independent yes votes to act, where $1\le r\le n$. Suppose it acts with $m\ge r$ votes in favor. Fix one yes voter. In a comparison that holds the other votes fixed, switching that vote would defeat the proposal exactly when $m=r$.

A weaker test of contribution asks how many **other** votes must change before this vote would be decisive. Allow any changes, keeping the proposal successful until the selected vote switches. The minimum is $m-r$. There must be exactly $r-1$ yes votes among the others at that point. Changing $m-r$ of the other yes votes suffices. This is the voting example behind [Chockler and Halpern's account](https://arxiv.org/abs/cs/0312038), under the simple threshold rule. More general causal models need to specify which contingencies count.

By contrast, a voter can guarantee passage against every profile of the others exactly when $r=1$. With three voters and a two-vote threshold, a supporter in a two-to-one decision made a difference without having unilateral control. With a one-vote threshold and unanimous support each voter had unilateral control, yet changing any one vote would have left the decision intact. Neither test specifies a duty to vote or an excuse for voting as one did.

## Persistence of conventions

For a finite group take binary actions, nonempty sets $N_a$ of observed peers excluding $a$, and thresholds $0<t_a\le1$. In a model of conditional imitation, agents simultaneously update the set $B$ of practitioners by

$$
F(B)=\lbrace a\mid |B\cap N_a|/|N_a|\ge t_a\rbrace.
$$

A self-sustaining practice is a fixed point. Both full and empty practice persist. This model is monotone under inclusion but trajectories need not converge. Two people copying each other alternate from a singleton. Holding one person permanently at one instead makes both adopt. Agents who always act at zero and agents conditionally copying peers are indistinguishable on a history of zero practice, but differ under that intervention.

**Exact link to incentives.** Give each person payoff zero for abstention and the observed peer fraction minus $t_a$ for adoption. Then $F$ is simultaneous best response with ties favoring adoption. When no feasible fraction equals its threshold, fixed points are precisely [strict equilibria](comparison.md#the-strict-equilibrium-test). With ties, every fixed point is still an equilibrium, possibly non-strict as in full practice at thresholds one. With peer approval required too, intersect $F(B)$ with those whose observed approval fraction meets a second threshold. This is the behavioral part of a [practice and attitude model](practice.md#practice-and-attitude-as-one-construction). It still leaves open whether anyone treats the practice as a standard.

## The distribution of institutional benefits

Fix group label $G$, case type $Z$ and a binary benefit $Y$ with both groups represented at each type. Let $r_g(z)=\Pr(Y=1\mid G=g,Z=z)$ and $p_g(z)=\Pr(Z=z\mid G=g)$. The difference in mean benefits between groups 1 and 0 equals

$$
\sum_z p_1(z)(r_1(z)-r_0(z))
+\sum_z (p_1(z)-p_0(z))r_0(z).
$$

Add and subtract $\sum_z p_1(z)r_0(z)$. With equal conditional rates the second term can still be nonzero. With identical mixtures a conditional difference can cancel across types. The decomposition depends on the choice of comparison weights and case types. Neither term alone identifies a cause.

For a structural alternative, let institutional arrangement $d$ induce access $a_d(u)\in\lbrace0,1\rbrace$ and success on admission $h_d(u)\in\lbrace0,1\rbrace$. Realized benefit is $Y_d=a_d h_d$. A claim that arrangement $d$ advantages one group relative to $d'$ can now mean

$$
\mathbb E[Y_d-Y_{d'}\mid G=1]>\mathbb E[Y_d-Y_{d'}\mid G=0].
$$

Take $h_d=h_{d'}=1$ and universal access under $d'$, but access only for group 1 under $d$. The claim holds with identical decisions on every admitted case. To attribute the arrangement to control by a group takes a further model, for instance [coalitional control](organizations.md#from-a-profile-to-a-single-act) of its adoption. A group can benefit from a choice it had no power to make.

These are specific questions about distribution, access and control suggested by [critical accounts of law and ideology](https://plato.stanford.edu/entries/law-ideology/). They require independently specified alternatives, affected groups and measures of benefit. They supply no automatic verdict about justification.

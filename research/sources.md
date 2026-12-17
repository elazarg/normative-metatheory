# Research trail

These sources motivate the observations used in the [current account](../README.md) and the alternatives in the [research notes](README.md). The results are conditional on the definitions in the notes. For the mathematics of recovering claim identity, see the [comparison with existing results](identification.md#mathematical-antecedents).

## Guidance

[Dietrich and List, *What Matters and How It Matters*](https://personal.lse.ac.uk/list/PDF-files/WhatMatters.pdf), especially appendices A and B, ask when rightness can be represented by comparison. Fixing the action vocabulary matters. The [violation representation](violations.md) fixes which standards may distinguish acts. A restriction to [consequences](https://plato.stanford.edu/entries/consequentialism/) has content only if the outcome map is fixed independently. With an arbitrary outcome map, take the identity to recover every ranking.

In [Dietrich and List, *Reason-Based Rationalization*, Theorems 1 and 2 in the working paper](https://personal.lse.ac.uk/list/PDF-files/Rationalization.pdf), the data are choices in contexts, and the property system matters to rationalizability. Our [joint representation](../theory/systems.md#joint-representation-of-rankings-permissions-and-recognition) takes a ranking as part of the data. It permits a strictly better act to remain optional and can prohibit every offered act. The [fixed-stock test](../theory/realization.md#existence-and-uniqueness-from-partial-observations) asks whether independently given contents can explain the observations.

[Deontological constraints](https://plato.stanford.edu/entries/ethics-deontological/) motivate filtering. [Supererogation](https://plato.stanford.edu/entries/supererogation/) motivates allowing the morally better act to be optional. A permission set alone loses both the ranking and the distinction between explicit permission and silence discussed by [Bulygin, §6](https://sa-logic.org/sajl-v1-i2/02-Bulygin-SAJL.pdf). Different [senses of a moral code](https://plato.stanford.edu/entries/morality-definition/) give the same class if they impose no different restrictions on the maps.

[Campbell Brown, *Consequentialize This*, Proposition 1](https://www.pure.ed.ac.uk/ws/files/12473535/BROWN_C_Consequentialize_This.pdf#page=24) characterizes his representation by maximization in terms of agent neutrality, absence of moral dilemmas and a dominance condition. As in [Dietrich and List](https://personal.lse.ac.uk/list/PDF-files/WhatMatters.pdf), the method is to ask which patterns of judgments admit a common explanation. [Chapter 1](../theory/systems.md#joint-representation-of-rankings-permissions-and-recognition) changes both the observations and the representation. It takes rankings, permissions and recognition together and allows a permitted act to have a strictly better rival.

[Hansson, *The Structure of Values and Norms*, chapter 10](https://www.cambridge.org/core/books/abs/structure-of-values-and-norms/situationist-deontic-logic/276D6333332AD54821C289934B62F7C0) studies prescriptive predicates of different strengths. Section 10.4 concerns representation theorems. The [positivity comparison](ethics.md#the-cost-of-a-rescue) here uses Hansson's earlier article. The precise relation of the book's representation theorems to the joint test remains to be checked.

## Practice and force

[Convention](https://plato.stanford.edu/entries/convention/) and [collective intentionality](https://plato.stanford.edu/entries/collective-intentionality/) distinguish coordination, transmission and joint commitment. [Bicchieri and Xiao](https://repository.upenn.edu/bitstreams/f10091be-9524-4110-8fe7-353b2855c985/download) and the [social norms survey](https://plato.stanford.edu/entries/social-norms/) distinguish empirical and normative expectations. The [customary international law conclusions, §§2, 3 and 9](https://legal.un.org/ilc/texts/instruments/english/draft_articles/1_13_2018.pdf) distinguish practice from acceptance as law. The binary observations in the [force note](practice.md) illustrate the mathematics only.

The coordination examples draw on [strict Nash equilibrium](https://ocw.mit.edu/courses/6-254-game-theory-with-engineering-applications-spring-2010/97f5dc3eb3cf5685c7d44adb5035e5ac_MIT6_254S10_lec10.pdf#page=8), [partition models of common knowledge](https://plato.stanford.edu/entries/common-knowledge/) and [signaling games](https://sites.socsci.uci.edu/~bskyrms/bio/books/signals.pdf).

## Legal validity and authority

[General jurisprudence](https://plato.stanford.edu/entries/lawphil-nature/) distinguishes a valid norm from a legal system. [Kelsen](https://plato.stanford.edu/entries/lawphil-theory/) motivates generation from authorized bases. [Hart and the positivist debate](https://plato.stanford.edu/entries/legal-positivism/) motivate source restrictions and incorporated tests. The upper bound by moral force is one simplified hypothesis related to [natural law theories](https://plato.stanford.edu/entries/natural-law-theories/). [Greenberg](https://yalelawjournal.org/article/the-moral-impact-theory-of-law) motivates examining moral changes attributed to institutional events. [Interpretivist](https://plato.stanford.edu/entries/law-interpretivist/) explanations can differ while every observable map agrees. Recovering an explanation then requires richer data.

[Hohfeldian positions](https://plato.stanford.edu/entries/rights/), [promises](https://plato.stanford.edu/entries/promises/), [institutional power](https://www.doc.ic.ac.uk/~mjs/publications/InstitPower.pdf), [constitutive rules](https://plato.stanford.edu/entries/social-institutions/) and [games](https://plato.stanford.edu/entries/sport/) motivate separating permission from institutional effects.

## Records and adjudication

[Legal evidence](https://plato.stanford.edu/entries/evidence-legal/), [epistemic updates](https://plato.stanford.edu/entries/dynamic-epistemic/) and [legal probabilism](https://plato.stanford.edu/entries/legal-probabilism/) motivate different choices of view. [Kolodny and MacFarlane](https://web.stanford.edu/~cleoc/kolodny-macfarlane-2010-ifs-oughts.pdf) motivate information-relative guidance.

For [rulings](https://www.law.cornell.edu/wex/ruling), [Hart, chapter VII §3](https://bpb-us-e1.wpmucdn.com/blogs.cornell.edu/dist/5/5699/files/2015/06/HartHLATheConceptofLawCh7-216f8oy.pdf) separates finality and infallibility. [Precedent](https://plato.stanford.edu/entries/legal-reas-prec/) concerns influence on later decisions. [Holmes](https://cyber.harvard.edu/eon/ei/elabs/majesty/path.html) motivates predicting official behavior. A set of possible or permissible acts alone determines no probability distribution over them.

## Three representation results

These mathematical correspondences help separate what a model assumes from what the observations can identify.

- [Withdrawal of evidence](support.md#recovery-of-grounds-by-withdrawal) uses the blocker of a finite family of sets. Once redundant supersets are removed, taking minimal hitting sets twice recovers the original family. See [*Hypergraphs*, §77.6, Theorem 77.1](https://www.lamsade.dauphine.fr/~cornaz/Enseignement/M2_MODO/DATA/C8.PDF#page=5).
- [Total demand under exclusive credit](performance.md#identification-by-withdrawal) is an integer weighted coverage function. Each statement covers a set of claims and the total counts each covered claim once with its weight. Compare [Chakrabarty and Huang, *Testing Coverage Functions*, Theorem 1.1](https://arxiv.org/pdf/1205.1587#page=4). Here the observation budget limits the number of statements withdrawn at a time.
- [Separating questions into independent blocks](readings.md#the-finest-independent-partition) is prime factorization of a finite relation under Cartesian product. See [Olteanu, Koch and Antova, §6.1, Proposition 10](https://ora.ox.ac.uk/objects/uuid%3Af3203a80-a683-4f37-b700-e7ef1f8bb779/files/m38da55e6672d903e6e0220783d024676#page=16). [Preserving a particular decision](composition.md#joint-information-needed-for-a-decision) can require fewer joint observations than recovering the relation.

## Memory and authority

[Hart, chapter VII](https://bpb-us-e1.wpmucdn.com/blogs.cornell.edu/dist/5/5699/files/2015/06/HartHLATheConceptofLawCh7-216f8oy.pdf#page=13) motivates [the comparison of legislative powers](law.md#legislative-power-and-entrenchment). The model measures which duty sets one legislative act can still produce. Its conclusions depend on the agenda and the permitted acts.

The [transmission model](force.md#observable-effects-of-hidden-standards) uses the powerset construction and Myhill–Nerode equivalence. [Brzozowski, Jirásková and Li](https://arxiv.org/abs/0908.2083) give the terminology for ideal languages. [Héam, *On shuffle ideals*, Theorem 1.2](https://www.numdam.org/item/ITA_2002__36_4_359_0.pdf#page=3) gives the finite generation result used there.

## Comparing formalizations

The [Unitary Normative Core](https://github.com/racoci/metaethics/tree/52c18fd685f763cfc18d35ef4d4cee180b43784e) also separates reasons from what an agent ought to do. In its [Lean definitions](https://github.com/racoci/metaethics/blob/52c18fd685f763cfc18d35ef4d4cee180b43784e/UNC.lean) and [Isabelle definitions](https://github.com/racoci/metaethics/blob/52c18fd685f763cfc18d35ef4d4cee180b43784e/UNC/UNC.thy), a perspective at a world selects a set $B$ of worlds. A proposition is obligatory if true throughout $B$ and permissible if true somewhere in $B$. The relation saying which reasons support an action has its own comparison across perspectives.

Here is an exact point of contact. When every proposition is available as a test, two selections agree on all obligations iff they are equal. Apply the obligation test of each selection to the other selection itself to get both inclusions. This is the subset argument in our [guarantee summary](../theory/realization.md#preservation-of-recognition). Our guarantee also requires availability. An empty selection makes every universal obligation test pass, whereas an unavailable action guarantees nothing. The difference disappears on nonempty selections with the same space of outcomes.

This comparison uses the definitions. In the linked revision the successor case of [`char_form_property`](https://github.com/racoci/metaethics/blob/52c18fd685f763cfc18d35ef4d4cee180b43784e/UNC/Bisimulation.lean#L163-L192) still uses `sorry`. That proof concerns characteristic formulas and is separate from the equivalence above.

## Other points of entry

[Roles](roles.md), [organizations](organizations.md) and [documents](documents.md) distinguish office, party, collective act, instrument and copy. The [implementation model](implementation.md) combines those distinctions in a test for independent review. For explanations of validity, direction, deliberation and obedience see [authority](authority.md). For policies, character and behavior see [planning](plans.md), [moral assessment](ethics.md) and [causal models](causes.md).

# What a register must remember

[Reading guide](README.md) · [Proof guide](../Normative/README.md) · [Research notes](../research/README.md)

A club treasurer knows that the panel will award one bus. Two teams have applied. The treasurer can buy a voucher that either team can redeem, or reserve a bus in a particular team’s name. One voucher suffices. One named reservation may fail.

Suppose the club wants to simplify its register. What would it lose by keeping only the amount due? We can give an exact answer for each of several uses. One result connects all four chapters. Under the assumptions below, **the counts identify which claims persist up to renaming exactly when every explanation of the counts allows the club to set priorities without learning which file the panel used**. This statement concerns priorities chosen with the rules of the institution in hand. A treasurer who also lacks those rules faces a different problem.

## From an act to a decision

| What the club asks | What connects the observations | Where the connection can fail |
|---|---|---|
| Did the secretary bind the club? | A grant in force can give the secretary authority to bind the club. If signing creates a duty, [inertia](systems.md#a-frame-and-four-observations) implies that the signature counted. | A recognized act can leave all standards unchanged. A change in guidance alone can come from a change in circumstances. |
| What will the panel establish? | [Evidence and warrant](cases.md) constrain the panel's permissible rulings. | A final ruling can be unwarranted. A warranted finding can be false. |
| What does the club owe now? | A recognized constitutive ruling replaces the claims on the docket by the awards. | A declaratory ruling can leave the original obligations intact. |
| How many buses are needed? | [Exclusive credit](recovery.md#observations-and-assumptions) turns live claims into a sum of demands. | The amount can hide which creditor can release a claim. |
| Which reservations can be made in advance? | The club needs a plan covering every claim possible at its [report](realization.md#overlapping-reports). | Having enough buses in each case can leave no common assignment. |
| Can an auditor tell whether the club could succeed? | Information about the rule, the reports and the possible histories determines the opportunities. | A successful trip alone leaves earlier alternatives and [responsibility](responsibility.md#the-limits-of-a-noon-record) unsettled. |

Each row has its own assumptions. To join the rows, carry the same possible case through them. For instance, the reading that supports an award also determines which creditor can release it. Choosing a new reading at the release stage can invent a power that no creditor has under the original reading. [The joint information test](../research/composition.md#joint-information-needed-for-a-decision) characterizes which guarantees survive that loss of correlation.

## What can count as the source of the duty?

A club rule, an accepted practice and a moral undertaking might all require the same trip. Even perfect evidence about who got on the bus could leave these accounts indistinguishable. One way to compare them is to specify which facts each assessment may use and vary one at a time. A vote can change the secretary's powers while the parties' expectations remain fixed. A change of practice can affect a convention while the official text remains unchanged. Those contrasts require a frame in which the facts can vary independently.

For a more demanding comparison, suppose the legal duty must begin with a recognized act that **newly** creates a moral duty and must persist while the moral duty does. If the moral account can consult the entire history, it can copy the legal duties. Only a [restriction on their origins](systems.md#legal-origins-under-the-moral-impact-account) remains. If it can consult only the parties' circumstances, two offices dealing with identical circumstances must receive the same moral assessment. A legal addition now requires moral absence just before the act and presence just after. Those requirements can conflict across cases.

The [test for shared moral inputs](../research/law.md#when-moral-assessment-has-limited-inputs) propagates the required judgments between cases. It also covers a variant in which an obligation depends on practice and a hidden endorsement. The same mathematical issue will recur for the treasurer. Which choices can be made separately in each case, and which must agree across cases?

## One case with two explanations

Take two pieces of evidence, a letter and the minutes. The judge follows the evidence rule. Only positive grounds are allowed, possibly requiring several items together. A recognized ruling creates the claims affirmed. Both claims below need one unit, with the same release powers. The counts come from hearings run separately on different records.

| Evidence admitted | Units due | Separate grounds | Alternative and joint grounds |
|---|---:|---|---|
| Neither | 0 | None | None |
| Letter only | 1 | East | East |
| Minutes only | 1 | West | East |
| Both | 2 | East and West | East and West |

In the last column either document supports East and West needs both. No release test distinguishes the two columns. Suppose the report says that exactly one document was admitted. A common reservation requires **two** units under separate grounds and **one** under alternative and joint grounds. If the team names are known but the explanation is hidden, a plan guaranteeing success in both columns must reserve both.

A further restriction can change the answer. If every supporting item suffices on its own, the last column is ruled out. The [joint evidence and release tests](../research/observations.md) recover all amounts by ground set and release profile in that model. The interpretation of a count depends on the rule that produced it.

## The cost of acting before the file is known

Work first within one release profile. Let $A(s)$ be the set of named unit claims established on record $s$ and let $f(s)=|A(s)|$. Use the finite ordered family of tested records from [chapter 3](recovery.md#bounds-on-changes-in-claim-identity), with the empty and full records included. Every assignment increasing under record inclusion is allowed. A plan $B$ reserves one unit for each name it lists. Extra reservations are allowed. Its cost is $|B|$, and the permitted plans are

$$
L_A(s)=\lbrace B\mid A(s)\subseteq B\rbrace.
$$

This is a [compliance rule](systems.md#from-force-to-guidance) with one mandatory standard per live claim. An act that omits a claim violates its corresponding standard. The club can make the reservations before the panel announces its file. This differs from [allocating performance after the awards are known](cases.md#performance-and-discharge).

For a report leaving just $s,t$ possible, the least budget for a common plan is

$$
|A(s)\cup A(t)|=f(t)+|A(s)\setminus A(t)|.
$$

Recall the distance $d(s,t)$ obtained by charging zero to move up the record order and the drop in count to move down, then minimizing over paths. By the [sharp bounds](recovery.md#bounds-on-changes-in-claim-identity), the range of least budgets across explanations consists of **every integer** from $\max(f(s),f(t))$ through $f(t)+d(s,t)$. The upper endpoint is the budget that suffices in every explanation when the planner learns the assignment before reserving. In the table the distance between the two singleton files is one.

For example, two incomparable files each requiring five units have distance one if their union requires six and only those three records and the empty record are tested. Learning which file the panel used then saves at most one advance reservation. In a file of many possible records, different pairwise savings may require different explanations. The [calculation for many records](../research/reservations.md#one-budget-for-a-whole-report) gives the exact range without assuming that the pairwise extremes can occur together.

## When priority rules can replace information

Suppose the menu of plans may change after the treasurer sets priorities. At each report the club chooses a preorder on plans. It allows any maximal plan on the menu. Whenever the actual record admits a compliant plan on that menu, every allowed choice must comply. We call such priorities **aligned**. All menus are in scope, including two-plan menus. Reports may overlap.

**For a known assignment**, aligned priorities exist iff the claim sets at each report are nested by inclusion. To see this, $L_A(s)\subseteq L_A(t)$ iff $A(t)\subseteq A(s)$. The forward implication uses the plan $A(s)$ itself. Apply the [objective theorem](alignment.md#one-objective-for-several-situations). In particular two incomparable sets of claims give a menu consisting of just those sets as plans. Each file permits only its own plan. No ranking works in both.

For a positive construction, rank a plan at least as high as another if it covers every file the other covers behind this report. When the claims are nested, a plan covering the actual file strictly outranks any plan failing it. This is the violation ranking again, this time taking each possible file as one standard. The same test determines when the report is as useful as full information for deciding **whether a policy exists** on every remaining file and menu, [even with overlapping reports](../Normative/ReportChoice.lean).

**For an auditor who knows only the counts**, there are three questions. Write $s\sim_i t$ when report $i$ is possible on both records. The reporting rule is fixed independently of the explanation.

| Question | Exact test in one release profile |
|---|---|
| Can some explanation admit aligned priorities? | Yes for every consistent count table. |
| Does every explanation admit aligned priorities of its own? | For every $s\sim_i t$ with $f(s)\le f(t)$, require $d(s,t)=0$. |
| Can the same priorities on actual names work in every explanation? | With every renaming allowed on a fixed set of $n=f(I)$ names, each count must be zero or $n$. |

**Proof.** For the first row give each record the first $f(s)$ names in a common list. For the second, nesting with $f(s)\le f(t)$ requires $A(s)\subseteq A(t)$, including equality at equal counts. The sharp upper bound says this is forced exactly when $d(s,t)=0$. If it fails, the counterexample for that pair suffices to refute the universal statement.

For the third row, take a record with a nonzero count below $n$. Swap one present and one absent name throughout an explanation. The two sets now required on that very record have equal size and are distinct. They require opposite strict preferences on a two-plan menu, even with a perfect report of the record. Conversely counts zero and $n$ fix the empty and full sets. They are nested. $\square$

**The link with identity.** Give everyone the same blank report. The second test now applies to every pair. It is precisely the [criterion for identification up to one renaming](recovery.md#uniqueness-up-to-a-renaming-of-claims). This proves the claim at the start. For a chain with counts $0,1,2$ that criterion holds, yet the third test fails. Identifying an explanation up to renaming leaves open where to send a bus whose destination has to be named.

For several release profiles, a zero distance must hold in **every** profile in the same direction. Counts and release tests can then identify each profile perfectly while leaving the dispatcher in need of a report. [Reservations and reports](../research/reservations.md) derives the minimum number of messages, the comparison between two imperfect reporting systems and the inference available from the counts alone.

[Lean proofs of the budget and three priority tests](../Normative/ClaimChoice.lean)

## When can we use one witness for all explanations?

A witness could be a ranking, a dispatch policy, a single date by which payment is always made, or a procedure for obtaining an answer. Let $P_w$ contain exactly the cases in which witness $w$ succeeds. A family $T$ passes when some $w$ satisfies $T\subseteq P_w$.

The last two rows of the table differ in the order of two choices. In one the explanation is fixed before we choose the ranking. In the other the ranking comes first. There is an exact condition under which the order makes no difference **for every such task**.

**Theorem.** Let $\mathcal D$ be a nonempty class of candidate families of cases. Then

$$
(\forall T\in\mathcal D\ \exists w,\ T\subseteq P_w)
\quad\Longrightarrow\quad
(\exists w\ \forall T\in\mathcal D,\ T\subseteq P_w)
$$

holds for all witness sets and success assignments iff $\mathcal D$ has a greatest member under inclusion.

**Proof.** Choose the witness for the greatest member. Conversely, let the witnesses be the candidate families themselves, with $P_w=w$. Each candidate is its own witness. Any common witness must be a greatest member. $\square$

This explains why a similar-looking inference works in some parts of the theory.

* In the [fixed scheme](realization.md#existence-and-uniqueness-from-partial-observations) a greatest consistent stock realizes every individually possible prohibition together. A policy that must avoid every live prohibition can be tested there. Extra requirements such as being able to exercise a particular power need their own argument.
* With a fixed number of named claims, two possible one-claim sets can have a two-claim union inconsistent with the count. The largest set of individually possible names may therefore be unavailable as an explanation.
* When the auditor knows just which records can occur and allows arbitrary families of histories, there **is** a greatest compatible family. That fact connects the priority question to the [audit of a payment deadline](time.md#the-deadline-implicit-in-a-guarantee).

## Complete registers and finite evidence

Let $E(h)$ be the records that history $h$ can supply. These might be all its finite prefixes, or separate reports of individual facts. Write $R(T)=\bigcup_{h\in T}E(h)$. Suppose the auditor knows the complete set $Z=R(T)$. Define

$$
H_Z=\lbrace h\mid E(h)\subseteq Z\rbrace.
$$

Every compatible family is contained in $H_Z$, and $H_Z$ has exactly the given records because it contains $T$. The following are distinct inferences.

| What the auditor knows or asks | Exact test |
|---|---|
| Some compatible family passes | Some $w$ satisfies $Z\subseteq R(P_w\cap H_Z)$. |
| Every compatible family passes | Some $w$ satisfies $H_Z\subseteq P_w$. |
| A sample $F$ of observed records refutes success | For every $w$, some record in $F$ lies outside $R(P_w)$. |

For possibility, the proposed family $P_w\cap H_Z$ supplies all required records and no extra ones. Conversely any successful compatible family is contained in such a family. Necessity uses the greatest-member theorem. For a sample, other records might still occur. If a single witness survives, $P_w$ itself can explain the sample.

For example, a history of successful delivery supplies a booking and a receipt. A history of failure supplies only the booking. A **sample** showing the booking permits success. A **complete** register containing only the booking rules it out. This is why the first row restricts the sources of the records to $H_Z$.

For finite samples, each record rules out a set of candidate witnesses. A refutation must cover them all. This gives a common account of three audit results.

* A common response on a fixed menu can need [one record per act](../research/hyperproperties.md#one-decision-rule-across-cases).
* Priorities for every menu can be refuted by [two records](../research/alignment.md#two-records-against-a-common-objective) certifying opposite required comparisons at one report.
* A common payment deadline cannot be refuted by any finite sample of payment prefixes. Every such sample fits some sufficiently late date. With the complete prefix register, the all-zero history belongs to $H_Z$ exactly when no finite bound works.

The same reasoning applies to a **strategy** if each case specifies its responses to all relevant interventions and $P_w$ tests the strategy on that case. If the record supplies only the course actually taken, the alternatives may be unidentified. [The missed inquiry](responsibility.md#the-limits-of-a-noon-record) shows this even when the actor's final decision problem is known exactly.

[Lean proofs for common witnesses](../Normative/CommonWitness.lean)

## What an update can reveal

The treasurer may need the register again tomorrow. To preserve current answers, equal entries must give equal answers. To let the register update itself, equal entries must also have matching [successor entries](realization.md#preservation-of-recognition) for each event, including the distinction between acceptance and rejection when it matters.

A converse inference becomes possible when the act is the only new input to a deterministic rule on stocks. Suppose a filing leaves today's duties unchanged. A later inspection creates a duty if the filing occurred and creates none if it was omitted. The filing must have counted. A rejection would have left the same stock facing the same inspection. With a calendar or other independent inputs, those inputs also have to match.

We can sometimes infer rejection too. Suppose two independently switchable grants each leave the register empty after a filing, yet together produce a duty. Under independent transmission of the live standards, the two separate attempts cannot both have counted. The [hidden recognition theorem](../research/recognition.md) determines whether the entire record has a common explanation and whether rejection is unavoidable. Its extension to [rankings and permissions](../research/recognition.md#when-the-observations-are-rankings-and-permissions) explains why fitting each date separately can fail.

The club can now specify what its register is for. A balance settles the voucher budget. A register of release profiles can update that budget when creditors act. The claim names and the information reaching the planner determine which reservations can safely be made. Evidence about earlier opportunities, the rule of transmission and the possible futures is needed for the further inferences about responsibility and power.

[Introduction](README.md) · [Case studies](README.md#case-studies-in-responsibility-and-performance) · [Remaining questions](../research/README.md#open-problems)

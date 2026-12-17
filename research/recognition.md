# Which attempts counted?

Two grants, $p$ and $q$, can be added independently to a charter. A clerk attempts to register a promise. We see the duties in force after the attempt. We cannot see the receipt.

| Founding grants in addition to the permanent token | Duty after registration is attempted |
|---|---|
| Neither | None |
| $p$ alone | None |
| $q$ alone | None |
| Both | Provide a bus |

Suppose a grant lets the clerk transmit the **whole** stock of standards, each according to its own rule. If both single-grant attempts counted, [combining them](../Normative/Authority.lean) would give exactly the union of their effects. **At least one failed.** We cannot tell which. Let $p$ authorize the act and $q$ introduce the duty when the act counts. Or interchange their roles. Retain both grants and the duty whenever present. This explains the table even if we repeat the attempt indefinitely.

This inference uses independent transmission. A rule requiring joint approval to **create the duty** could recognize every attempt and produce the same records. The [exclusion test in chapter 4](../theory/realization.md#existence-and-uniqueness-from-partial-observations) leaves the effect of a recognized act largely free. Here we solve a different inverse problem, with a prescribed form of transmission and unknown grants.

## The experiment

Use the [founding bases](force.md#when-authorized-histories-differ) model. All alphabets and stocks are finite. We can add any finite number of silent standards. For each $L\subseteq P$ start with exactly the permanent token $g$ and the optional founders in $L$. There are no initial duties. Every event $e$ has a fixed grant list and a fixed relation $H_e$ on standards. We require $g\in H_e(g)$.

* With a live grant the step counts and sends $F$ to $\bigcup_{n\in F}H_e(n)$.
* Otherwise the step is rejected and leaves $F$ unchanged.

The lists and relations are shared across bases. The optional founders and the permanent token are distinct from the observed duties. Any word can be **attempted**. The data give $A_L(w)$, the set of duties after every such word at every basis. Time runs from left to right in words. In particular, $A_L(\epsilon)=\varnothing$. A **valid** word at $L$ is one whose successive attempts all count there. Validity is hidden.

We give a finite test when the data are supplied as finite transition tables with an output at each state. For abstract complete data the first necessary condition is finite memory. A finite stock gives at most finitely many different continuations. This assumption cannot be inferred from a finite sample of logs.

## Three verdicts and a short certificate

First test whether everything could count. In addition to the initial and memory conditions the exact tests are

$$
A_{L\cup M}(v)=A_L(v)\cup A_M(v),\qquad
A_\varnothing(v)\subseteq A_\varnothing(uv).
$$

The [all-authorized construction](force.md#combining-founding-grants) proves sufficiency. Give each optional founder its own finite machine for its singleton response. Start a copy of the empty-basis machine at every step from $g$. The suffix condition makes the additional copies harmless.

Failure has a certificate of at most **three** observations $(L,w,A_L(w))$, assuming the initial and memory conditions. Two suffice for a suffix violation. For a failed union take the two inputs and their union. The opening example with the three nonempty bases needs all three. In its entire table of repeated attempts any two entries fit universal authorization. For a positive entry paired with a nonempty-word negative, let a founder absent from the negative basis generate the duty on every step. For two positives either founder suffices. An empty-word negative imposes no restriction. With only negative entries never generate the duty. This is a [bound on evidence across histories](hyperproperties.md#evidence-from-several-executions) with one basis and one word per record.

A failed test alone cannot establish that the transmission account is viable. With just $g$, suppose a single event first creates a duty and then removes it. The first step must count, so $g$ authorizes that event forever. On each repetition it sends the duty again. Even hidden rejection cannot explain this record.

| All-authorized test | Hidden-recognition test below | Conclusion |
|---|---|---|
| Pass | Necessarily passes | Every attempt could count |
| Fail | Pass | Every explanation rejects some attempt |
| Fail | Fail | No common charter of this kind |

## Read the entire future of a record

Put $q_L(w)(v)=A_L(wv)$. Take the distinct functions as states $Q$, with output $o(q)=q(\epsilon)$ and transition $qe$ given by $(qe)(v)=q(ev)$. Write $q_L=q_L(\epsilon)$ and $q_0=q_\varnothing$. All states are reachable from some basis. This is the [continuation construction](interfaces.md#smallest-state-preserving-future-possibilities) for a [Moore machine](https://www.cs.cornell.edu/courses/cs4810/2025sp/Handouts/Rutten.pdf#page=195). Merge equivalent states first. On a finite table, partition by current output and split blocks by their vectors of successor blocks until stable. After $j$ rounds equality means agreement on all tests of length at most $j$, by induction.

**An attempt with $qe\ne q$ must count.** On rejection the same stock faces every continuation. A later inspection can therefore establish that an earlier filing counted even when the filing changed no visible duty. Conversely if $qe=q$, deleting the attempt preserves every duty observation. Whether the charter may delete it depends on the other bases.

In every explanation, deleting the rejected attempts gives a valid word with exactly the same final stock. We can work on the tree of valid words, provided any edge we omit leaves its observed state unchanged. This last condition recovers the answers on *all* attempted words by induction. [Lean checks](../Normative/Recognition.lean) the change test and the following persistence argument.

## The permanent token

Each word $v$ acts on **all** of $Q$ by a transformation $h_v$ with $q h_v=qv$. Multiply in reading order, $h_u h_v=h_{uv}$. Compute the least set $H$ of transformations containing the identity and closed under

1. multiplication of two members,
2. $h\mapsto h h_e$ whenever $q_0 h h_e\ne q_0 h$.

There are at most $|Q|^{|Q|}$ transformations. Test

$$
\tag{P}
o(q_0 h)\subseteq o(qh)\qquad(h\in H,\ q\in Q).
$$

**Why this is necessary.** If a word counts throughout from $g$ alone, it counts from every stock containing $g$ and produces at least the same standards. Induct on the word using monotonicity of grant presence and of direct image on the authorized steps. In particular, valid words from $g$ alone are closed under concatenation. The change test gives rule 2. Thus each $h\in H$ has **some** representative valid from $g$ alone. Apply this representative after any attempted history reaching $q$ to obtain (P). Equal transformations need not have identical recognition histories.

**A choice for the reconstruction.** Take as valid from $g$ the language

$$
K_0=\lbrace v\mid h_u\in H\text{ for every prefix }u\text{ of }v\rbrace.
$$

It is prefix closed and closed under concatenation. A missing next edge has unchanged residual by rule 2. During reconstruction a fresh copy starting from $g$ can contribute after any suffix in $K_0$. Test (P) ensures that its duty contribution is always allowed. We still have to make sure it cannot authorize a step we intended to reject at another basis.

## Keeping the optional founders consistent

For a word $v$ form a row $r$ indexed by the **nonempty** bases. Entry $r_L$ is $q_L(v)$ if $v$ is valid at $L$, and a dash ($\bot$) otherwise. A dash means this basis has left this branch. It can still be following a shorter word after deleting rejected attempts. The initial row has all entries $q_L$. Write $rh$ for entrywise application of a transformation, leaving dashes fixed.

**Outputs.** For each founder $p$ put

$$
C_p(r)=\bigcap_{L\ni p,\ r_L\ne\bot}o(r_L).
$$

Use the empty contribution for a founder occurring in no active entry. Keep only rows with

$$
\tag{O}
o(r_L)=\bigcup_{p\in L} C_p(r)\qquad\text{at every active entry}.
$$

On a common valid word the descendants of $p$ are the same wherever it started. A contribution from $g$ is common to all active entries, so on nonempty bases it can be included in every founder's allowance. This proves necessity, including when the singleton basis of $p$ has dropped out.

**Steps.** For an event $e$ try each subset $J\subseteq P$. Retain exactly the active entries with $L\cap J\ne\varnothing$, advancing each to $r_L e$. Replace the other entries by dashes. We may drop an active entry only if $r_L e=r_L$. Call the resulting legal successor $r[e,J]$. Such a mask describes every possible pattern of authorization on the active entries. Take the founders whose descendants supply a grant, using $P$ itself if $g$ supplies one.

Start with the rows passing (O). Repeatedly delete a row when either of the following conditions fails, writing $W$ for the rows still present.

$$
\tag{W}
rh\in W\quad(h\in H), \qquad
\forall e\ \exists J\subseteq P,\quad r[e,J]\text{ is legal and belongs to }W .
$$

Stop when there are no further deletions. There are at most $(|Q|+1)^{2^{|P|}-1}$ rows. This is a finite [safety game](https://www.logic.rwth-aachen.de/pub/graedel/CGLP15.pdf#page=4). The environment can demand a permanent continuation or name an event for which we must choose a legal mask. Deletion computes the greatest set closed under these requirements.

**Theorem.** A common charter exists exactly when (P) holds and the initial row survives (W), subject to the initial and memory conditions.

[The Lean proof](../Normative/Reconstruction.lean) gives both directions in `AttemptTable.realizable_iff` and the all-authorized test in `universal_iff`. It accepts any closed $H$ satisfying (P) and any family of rows satisfying (O) and (W) containing the initial row. Restricting $H$ to the least closure only removes obligations. Taking the union of all viable families preserves viability, so this certificate formulation is equivalent to the deletion test. The proof uses sets of states for entries. The initial row, transformations and masks only produce empty sets and singletons. [Theorem `deletion_iff`](../Normative/RecognitionTest.lean) proves the result directly for bounded iteration. Its conservative bound counts all set-valued rows. Starting from every row, the first round also checks (O).

**Necessity.** Collect the actual rows for every word, including words valid nowhere. They pass (O). Appending an event gives a legal successor by the preceding argument. For $h\in H$ append a representative valid from $g$ alone. It preserves every active basis and cannot restore a dropped one, giving precisely $rh$. No actual row can be the first deleted.

**Sufficiency.** Choose one legal surviving mask for each surviving row and event. **Always retain every active entry if this is possible**, using $J=P$ in that case. The resulting deterministic row machine starts at the initial row.

The key compatibility check is that every word in $K_0$ retains all active entries from any surviving row $r$. For each prefix $u$ of that word, $rh_u$ survives by (W). Induct along the prefixes. Keeping every entry on the next event leads to the next such row, so our preference for that choice ensures that we actually do so. This checks all restarts of $g$, even after a long past at a different basis.

Implement the machines by individual standards as follows.

* Give $p$ one silent token for each surviving row, with $p$ itself as its initial token. It grants $e$ just when $p$ belongs to the chosen mask. When the step counts, **every** such token transmits its successor token and all duties in $C_p$ at the successor row.
* For $g$ use the machine tracking the current transformation in $H$, starting at the identity. It grants $e$ just when the product stays in $H$. On such a step it sends the successor token and the duties at $q_0 h h_e$. On other counted steps that copy ends. The identity token is $g$ itself and always also sends $g$.
* Duty tokens grant nothing and send nothing. Every token and relation used here belongs to a finite list. Silent tokens impose no requirements of conduct.

After a counted word, the permanent copies are precisely those for its suffixes in $K_0$, including the empty suffix. Equal copies may merge. From the empty basis the whole word contributes the prescribed answer, shorter suffixes add nothing outside it by (P), and concatenation closure prevents any shorter suffix enabling an extra step. From a nonempty basis the optional tokens supply the full answer by (O). By (P) and the compatibility check, permanent copies can add neither an unwanted duty nor an unwanted authorization. Thus the machines have the specified valid words and outputs. Missing edges preserve the observed continuation, which proves the claim for attempted words as well. $\square$

## Counting extra silent standards

A filing leaves the list of duties empty. On inspection the clerk sometimes has to arrange a bus. How many standards must the institution retain to distinguish the files? Count only **extra** standards, excluding the permanent token, the optional founders and all visible duties. Allow any of those named standards to grant authority and transmit other standards.

**The inspection bound.** Choose rows consisting of a basis and an attempted history ending with no visible duties. Choose columns consisting of one inspection event and a duty to look for. Each column must pass a control test. At the initial stock with **all** founders, the inspection provably counts and leaves its specified duty absent. Use the [continuation test](#read-the-entire-future-of-a-record) to certify that an inspection counts, even if its immediate effect is invisible.

Enter a one when the duty appears after the inspection. Enter a zero when it stays absent and the inspection provably counts. Leave all other entries open. A rectangle consists of a set of rows crossed with a set of columns.

**Every explanation needs at least as many extra standards as it takes rectangles to cover all the ones without covering any certified zero.** Indeed, the control test rules out every founder and the permanent token as a source of the column's duty. No visible duty is live at the start of any row. Each extra standard gives one rectangle. Take the rows where it is live and the columns where it transmits the indicated duty. A new duty requires a counted step and a source, so these rectangles cover every one. A counted step transmits the whole stock, so they miss every certified zero.

Here is why the open entries matter. Let a filing of type $i$ leave $g$, founder $p_i$ and a single extra standard $z$. Inspection $j$ needs $p_j$, which sends a duty to log the inspection. On every inspection $z$ sends the bus duty if the inspection counts. At the full initial basis each inspection produces only the log duty. After filing, the bus duty appears exactly on the diagonal. The other inspections are rejected. Treating those absences as certified zeros would charge one extra standard per file. One suffices. To implement filing, let $g$ authorize it and send itself and $z$, with only the matching founder sending itself.

### A family with exact cost

Choose any finite binary matrix $M$. Take two optional founders $p,q$. Starting with no duties or file, specify the observations after every attempted history by these rules.

* A filing of type $i$ replaces the file and clears both duties when $p$ is present. Otherwise it leaves everything unchanged.
* Inspection $j$ clears the file and replaces the duties. It always requires the clerk to log the inspection. It also requires a bus exactly when $q$ is present and the file held some $i$ with $M_{ij}=1$.

With both founders, the rows immediately after each filing and the columns testing for a bus give exactly $M$. The new log duty certifies every inspection in the matrix and at the control. The minimum number of extra standards is **the Boolean rank of $M$**, the least number of all-one rectangles covering its ones.

The bound above proves necessity. For sufficiency keep $g,p,q$ whenever present. Give $p$ the power to file. On a counted filing, $q$ sends one standard for each rectangle containing that row. Give $g$ the power to inspect and let it send the log duty on each inspection. Each rectangle standard sends the bus duty exactly on inspections in its column set. All other transmissions except the three persistence loops are empty. This also implements repeated filings, repeated inspections and the other founding bases.

For an $n$ by $n$ identity matrix the exact cost is $n$. Two diagonal entries in one rectangle would force a zero entry into it. More generally a pair of diagonal ones needs separate rectangles as soon as **one** crossed entry is a certified zero. And any positive cell forces a rejection somewhere. After filing then inspecting, neither singleton basis produces the bus duty and their union does. The inspections must have counted on both singleton bases because the log duty appeared. The [union law](../Normative/Reconstruction.lean) therefore places a rejection at the filing itself on at least one singleton basis.

[Lean checks the general bound](../Normative/Silent.lean) in `AttemptTable.Explains.inspection_bound` and the diagonal test in `RectangleCover.diagonal`. The [complete construction](../Normative/Inspection.lean) proves `Inspection.cost_iff` and `Inspection.filing_rejected`. The control and empty-row assumptions belong to the bound. Other histories can place additional constraints on a general charter.

## Locating a particular rejection

One can ask whether a **specified** attempt counted, or whether several guesses about receipts are jointly possible. Keep the complete finite-state duty data. The following extension deals with any finite list of such questions.

Let $d$ bound the lengths of the attempted histories in question, including the final acts. Guess the valid words through depth $d$ at every basis, with the empty word included and valid prefixes required. To read a log, start at the root and advance only on a guessed valid extension. Check the requested receipts there. Check that omitted edges preserve residuals, including at the empty basis. At each nonempty-basis row of depth below $d$ check that the guessed children are legal mask successors. Require also that any guessed valid word from $g$ remains valid after **every** valid prefix at every basis within the depth bound.

Repeat the theorem with three changes.

1. Seed $H$ also with the transformations of all guessed valid words from $g$. Test (P) and require **all** guessed rows to survive (W).
2. For the permanent machine use exactly the guessed language through depth $d$. Beyond that depth allow extensions as long as the transformation remains in $H$. The machine can remember the bounded prefix. This language is still closed under concatenation. Short concatenations pass the explicit prefix check. Longer ones pass that check up to depth $d$ and use closure of $H$ afterwards.
3. Use the guessed masks through depth $d$ and the original preference for full retention subsequently. The optional machines can likewise remember the bounded prefix. A permanent continuation starting before the cutoff retains all active bases up to the cutoff by the explicit check. From then on its successive full rows survive by (W) applied at its **starting** row, just as in the proof.

These tests are necessary by restricting any solution. The modified construction proves sufficiency. Thus try both answers to a particular receipt and retain the consistent ones. For the opening example either singleton receipt is possible, while both positive receipts together are impossible. This is the same [logic of challenging an observation](../theory/realization.md#existence-and-uniqueness-from-partial-observations) as in the fixed scheme. There need be no greatest pattern of recognition.

## When the observations are rankings and permissions

There is a useful extension from duties to [conduct](../theory/systems.md#joint-representation-of-rankings-permissions-and-recognition). Keep finite actors and acts, independent transmission, silent founders and fixed contents across histories. Take all comparisons and permissions as observed. Require menu independence and encode an output as the set of failed weak comparisons and forbidden singleton choices. A single standard contributes a **set** of these tests, determined by its satisfying acts and mandatory status. Union gives the response to a stock. The initial output must be empty, so all acts start tied and permissible in this version.

Fix a finite library of possible contributions. It can include all possible contents and both mandatory statuses. Check that every observed output is a union of library members. In (O) replace each intersection $C$ by

$$
\bigcup\lbrace D\mid D\text{ is a library member and }D\subseteq C\rbrace.
$$

This gives the exact test. Each founder's descendants can contribute only whole library members safe at every active occurrence of that founder. Conversely, send standards witnessing these unions in place of the duty tokens, and do likewise for the permanent outputs. They need no grants or outgoing edges. This proves the extension when distinct silent standards may be added freely. It does not cover a fixed bound on the number of standards or a requirement that the visible standards themselves exercise particular powers.

**A separation.** With two acts write $X,Y$ for prohibiting $x,y$ respectively and $F,G$ for the failures of $xRy,yRx$. Use three optional founders $a,b,p$ and one repeated attempt. Every initial output is empty. After the first attempt and every repetition the outputs are as follows.

| Optional founders | Output |
|---|---|
| Neither $a$ nor $b$, with or without $p$ | $\varnothing$ |
| $a$ | $F$ |
| $b$ | $Y,G$ |
| $a,p$ | $X,F$ |
| $b,p$ | $X,Y,G$ |
| $a,b$ | $Y,F,G$ |
| $a,b,p$ | $X,Y,F,G$ |

Every row separately has a [static representation](../theory/systems.md#joint-representation-of-rankings-permissions-and-recognition). A recommendation to choose $y$ gives $F$. Making it binding gives $X,F$. Requiring $x$ gives $Y,G$. A binding standard satisfied by neither gives $X,Y$ and no failed comparison. Unions of these contributions give the remaining rows.

Treated as four independent duties, the table has a simple transmission explanation. Keep the founders, let $a,b$ authorize the event, and have $a$ send $F$, $b$ send $Y,G$ and $p$ send $X$. But no fixed contents can implement the last contribution. At the first attempt the four bases $a,b,ap,bp$ must all count because their outputs change. At $ap$, the prohibition $X$ cannot come from $g$ or $a$, which would also supply it at $a$. It must come from $p$. The same descendants of $p$ are present at $bp$. The intersection of the outputs at $ap$ and $bp$ contains only $X$. A mandatory standard violated by $x$ either also bars $y$ or witnesses the failure of $xRy$. Both alternatives are excluded by that intersection. This contradiction survives arbitrary extra silent standards.

## Reproducing the finite checks

[recognition.py](recognition.py) implements the main theorem for duty sets, including a separate mode requiring every act to count. A successful result supplies a charter with explicit grants and transmissions. The verifier compares its reachable stocks with the given table by exhaustive exploration of pairs. The finite receipt and library extensions are proved above and are outside the program’s scope.

Run the opening example from the repository root.

~~~sh
PYTHONPATH=research python3 - <<'PY'
from recognition import Table, synthesize

# Roots in order of bit masks 0, p, q, p+q. State 2 carries the duty.
data = Table((0, 0, 0, 1), (0, 0, 1), ((0,), (2,), (2,)))
charter = synthesize(data)
assert charter is not None and charter.verifies(data)
assert synthesize(data, require_all=True) is None
PY
python3 research/test_recognition.py
~~~

[The tests](test_recognition.py) enumerate two events on three states with duty masks $0,0,1$, independently assigning each of four bases one of the two initially empty states. Of $3^6\cdot 2^4=11{,}664$ labeled tables, 3,392 admit universal recognition, 134 require a rejection and 8,138 have no explanation. These are counts of tables, including equivalent presentations. The tests check every constructed charter, compare universal recognition with the independent union and suffix laws, and require successful reconstruction on 1,000 seeded examples generated from four-token charters. They supplement the proof. The procedure is intended for small alphabets and few founders.

[Transmission with observed recognition](force.md#when-authorized-histories-differ) · [Research index](README.md)

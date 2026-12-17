# Research notes

The [four chapters](../theory/README.md) study one family of models in detail. These notes vary the assumptions. Each note states the features held fixed across the comparison, the observations available to an investigator and the changes the investigator may make.

For example, a ranking can be known in advance, in which case we can test whether a rule selects the highest ranked options. If the ranking is hidden, the same choices might be consistent with several rankings. The [comparison of observable implications](expressiveness.md#projection-onto-selected-observations) gives results of this kind across several theories.

[Introduction](../theory/README.md) · [References](../REFERENCES.md) · [Proof guide](../Normative/README.md) · [Discuss a model](https://github.com/elazarg/normative-metatheory/discussions)

## Systems and their origins

The models in [chapter 1](../theory/systems.md) differ in the sources of their standards, the choices they permit and the way standards enter or leave force.

| Subject | Research notes |
|---|---|
| Sources of legal authority | [Kinds and dependence on inputs](kinds.md) · [Public institutions, custom and legal origins](law.md) |
| Preference and permission | [Choice on menus](models.md) · [Rankings from violations](violations.md) |
| Alignment between systems | [Compliance and alignment](../theory/alignment.md) · [Information needed to choose and to audit](alignment.md) |
| Objects of moral assessment | [Acts, codes and character](ethics.md) · [Plans, policies and feasibility](plans.md) |
| Conventions and collective conduct | [Practice and acceptance](practice.md) · [Joint guidance and equilibria](comparison.md) |
| Obedience and the exercise of power | [Reasons for action and obedience](authority.md) · [Power, amendment and finality](institutions.md) |
| Inference from observed conduct | [Hidden standards and transmission of authority](force.md) · [Changing authorization](force.md#when-authorized-histories-differ) · [Observable implications of theories](expressiveness.md) |

## People, institutions and information

[Chapter 2](../theory/cases.md) takes the parties, the admitted record and the official's role as given. These notes vary those inputs. The same person can witness an event and judge the matter. The assignment of those roles, the rules governing that assignment and the admissibility of personal observations can vary independently.

| Subject | Research notes |
|---|---|
| Representation and conflicts of role | [Persons and offices](roles.md) · [Participation and disqualification](participation.md) |
| Collective agency | [Organizations and collective acts](organizations.md) · [Institutional functions and repair](implementation.md) |
| Testimony and admissibility | [Communication](communication.md) · [Evidence, proof and adjudication](adjudication.md) |
| Information available to an actor | [Belief and common knowledge](belief.md) · [Memory and decision capacity](capacity.md) |
| Investigation and prediction | [Inquiry and foresight](inquiry.md) · [Behavior and social reproduction](causes.md) |
| Transmission across time | [Channels and guarantees](communication.md#channels-and-guarantees) · [Messages to a later self](capacity.md#messages-to-a-later-self) |
| Prevention and responsibility | [Matching outcomes across interventions](causes.md#matching-outcomes-across-interventions) · [Responsibility for a missed inquiry](../theory/responsibility.md) |
| Instruments and records | [Documents, meaning and control](documents.md) |

## Cases and recovery

[Chapters 2](../theory/cases.md) and [3](../theory/recovery.md) follow identified claims through one model of a hearing. Each note below changes what is supplied or what can be observed.

| Subject | Research note |
|---|---|
| Evidence and conflict | [Grounds, priorities and withdrawals](support.md) |
| Interpretation across provisions | [Joint readings and marginal probabilities](readings.md) |
| Performance and discharge | [Credit, shortfall and timing](performance.md) |
| Obligations over time | [Deadlines and eventual payment](../theory/time.md) · [Requirements on families of histories](hyperproperties.md) |
| Information needed for a decision | [Substitution and correlations](composition.md) |
| Identification of claims | [Evidence rules, untested records and simultaneous bounds](identification.md) |

## Comparing representations

[Chapter 4](../theory/realization.md) fixes the questions a representation must answer. The [desk example](../theory/realization.md#overlapping-reports) separates recovering a fact from choosing an act. Three variations matter when someone acts on a representation.

- [Recognition and paths](interfaces.md#separating-recognized-and-rejected-outcomes) asks when the same balance needs two distinct successor states and when a set of complete histories suffices.
- [Simplifying reports](inquiry.md#simplification-of-reports) compares optimal adaptive inquiries, including a failure when a request can be unavailable.
- [Changing the possibilities](belief.md#knowledge-under-restrictions-on-the-record) tests whether narrowing the file silently changes what a person knows.

## Shared mathematics

- [Constructions](constructions.md) gives the common calculations for dependence on a view, joint choice, generation, comparison and update.
- [Interfaces](interfaces.md) asks which data must cross between two descriptions or survive into the future.
- [Order theory](information.md) treats the fragment closed under arbitrary unions and intersections. The restrictions matter when a rule needs two inputs jointly.

<a name="questions-within-scope"></a>

## Open problems

**Economy of observation.** The [bound on the size of joint tests](identification.md#bounds-on-the-size-of-joint-tests) uses only total demand and allows every combination of evidence and releases up to a given size. For a specified family of claims it may be possible to omit many tests. A characterization of the smallest sufficient collections remains open.

**Simultaneous bounds on ordered records.** For incomparable records [Sullivant's criterion](identification.md#the-exact-graph-criterion-for-incomparable-records) settles exactly when fractional feasibility suffices for every integral dataset. With inclusions we have a [sufficient condition and necessary tests](identification.md#bounds-for-ordered-records). Testing the antichains of the original order alone misses obstructions exposed by contracting blocks. We lack a characterization for a given order and set of comparisons. Complete columns on a chain have a separate [direct test](identification.md#nested-targets).

**Hidden recognition.** The [test across founding bases](force.md#when-authorized-histories-differ) assumes recognition is observable. If we observe only the duties in force after each attempted act, we would like to distinguish cases that require at least one rejected act from those in which all attempts could have counted.

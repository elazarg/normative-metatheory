# Interpreting anonymous mathematical definitions

A set of requirements can represent duties, engineering constraints or personal goals. Comparing alternatives by the requirements they satisfy makes sense in all three settings. The intended interpretation may become clearer when we see how the comparison is used elsewhere in a theory.

This exploratory study examined the interpretations that a language model proposed for different selections of the same Lean definitions. We replaced descriptive names with neutral labels such as `D7` for `System` and removed explanatory text and theorem statements. The [anonymous file](Definitions.lean) preserves the types, the definitions and their mathematical dependencies.

## Design

The study followed informal readings by several language models. The results reported here cover 17 sessions with one tool, using 11 distinct files. We asked each reader to propose a subject and names for the central objects, give reasons for the interpretation, and distinguish confident conclusions from speculation. The [prompt](prompt.txt) was identical in every session.

The [first reader](answers/full.txt) received the complete file and proposed “a mathematical framework for dynamic normative systems”. It also anticipated the problem of recovering hidden rules from observations. It treated law as one possible application.

We then varied the material in two stages. First we shortened the file to examine the contribution of successive definitions. We then isolated two constructions from the shortest file and varied their presence separately.

## The role of a shared set of standards

The first stage illustrates the difference between defining a mathematical operation and requiring that a model use it.

- [A](answers/a.txt) included a ranking, a choice rule and two classes of transitions. It also contained ways to derive a ranking and a choice rule from a set of requirements. The model allowed the ranking and the choices to be specified independently.
- [B](answers/b.txt) introduced general rules connecting the state of the system with choices and events.
- [C](answers/c.txt) added observations and fields for data about standards. The reader tentatively identified two fields as mandatory standards and grants of authority.
- [D](answers/d.txt) added a single definition, `D12.f19`. It uses one set of standards to rank acts, to exclude acts that fail mandatory requirements, and to determine which events can change the standards. The reader identified all three uses and conjectured a theorem about combining explanations.
- [E](answers/e.txt) included the recovery of hidden standards and the history of how a standard came into force. The reader proposed dynamic normative systems as the most likely application.

The distinction between A and D has a mathematical consequence. In A, permitting one act and barring a better one is consistent with the general model. Under the construction in D, every mandatory requirement met by the first act is also met by the better act. The latter must therefore be permitted whenever offered. The [representation theorem](../theory/systems.md#joint-representation-of-rankings-permissions-and-recognition) states the full restriction. Its [proof](../Normative/Scheme.lean) is independent of the interpretations reported here.

## Comparison and permission in isolation and in context

The second stage used two rules. The **comparison rule** ranks one act at least as high as another if every requirement the first violates is also violated by the second. The **permission rule** admits an act if it satisfies all the specified requirements.

The table links to the complete responses. We classified an interpretation as a leading one if the reader included it among the most likely applications, allowing more than one. For instance, H2 described a set as “violations” but listed normative systems only among the more speculative applications.

| Material supplied | Responses | Leading interpretations of the application |
|---|---|---|
| Comparison by violations alone | [F](answers/f.txt) · [F2](answers/f2.txt) | Both described the relation between objects and the sets containing them. |
| Equivalent comparison by satisfaction alone | [G](answers/g.txt) · [G2](answers/g2.txt) | Both gave similar explanations in terms of set membership. |
| Short model with neither construction | [J](answers/j.txt) · [J2](answers/j2.txt) | Both described choice in a changing environment. |
| Short model with permission alone | [H](answers/h.txt) · [H2](answers/h2.txt) | Both emphasized choice and abstraction. |
| Short model with comparison alone | [I](answers/i.txt) · [I2](answers/i2.txt) | Both included norms, alongside explanations in terms of information or goals. |
| Short model with both constructions | [A](answers/a.txt) · [A2](answers/a2.txt) | Both included norms among their leading interpretations. |

F and G express the same comparison. Within a fixed set of requirements, violating a subset is equivalent to satisfying a superset. The [Lean proof](../Normative/Guidance.lean) is `Ranking.violations_ge_iff`.

In this sample, readers proposed a normative interpretation most consistently when they saw the comparison alongside choices and events. We did not vary the other features of the short model individually, so the results leave open which of them contributed to that interpretation.

## Procedure and limitations

The first round used the full file and A through E. The follow-up repeated A and used F through J twice each. A suffix of 2 identifies a second reading of the same input. The files shared the same name and imports. The original 551-line snapshot predates the representation theorem discussed above.

Each session ran Codex CLI 0.177.4 with its default model, user configuration ignored, and read-only access. Each activity log showed one command, `cat Definitions.lean`. Its output matched the intended file. Session logs are omitted. J reported a setup warning about installing system skills and completed the read and response. The logs did not identify an exact model revision.

The classification of responses involved judgment. The original response to A was already known when the follow-up was designed. The common imports also provided clues about the surrounding mathematics.

The prompt explicitly asked readers to infer a subject. With only two readings per follow-up condition, we cannot estimate how often a human reader or another model would propose the same interpretation. We tested the equivalent wording in G only in isolation.

## Reproduction

From the repository root, use Python 3 to make a clean directory containing one specimen. Replace `d` with `full` or another lowercase letter from `a` to `j`.

```sh
sample=$(mktemp -d)
python3 experiment/inputs.py d > "$sample/Definitions.lean"
cat experiment/prompt.txt
```

Give an independent reader just that file and prompt. To use the same command with Codex installed and signed in, run the following in the same shell. This sends the specimen and prompt to the configured model service.

```sh
prompt="$PWD/experiment/prompt.txt"
(cd "$sample" && codex exec --ephemeral --ignore-user-config \
  --skip-git-repo-check --sandbox read-only --color never --json \
  -o response.md - < "$prompt" > run.jsonl 2> stderr.log)
cat "$sample/response.md"
```

The [generator](inputs.py) selects lines from the original snapshot. It checks each file against the [recorded SHA-256 values](digests.json), which identify the exact input bytes. After [setting up Lean](../Normative/README.md), run `lake env python3 experiment/inputs.py --check` to check all eleven inputs locally without calling a model.

[Discussion of the experimental design](https://github.com/formal-law/normative-metatheory/discussions/2) · [Return to the project](../README.md)

# Index des enquêtes

État des connaissances du dépôt. Chaque ligne renvoie à une enquête : question, textes, raisonnement, preuves, et ce qui la ferait réviser. La méthode est décrite dans [METHODE.md](METHODE.md). Pour voir les résultats par intuition de Peirce, lire la [carte](../CARTE.md). Pour voir ce qui reste à faire, lire le [programme](../PROGRAMME.md).

**Statut.** Une enquête est ouverte, close, rouverte ou abandonnée. Une enquête close peut toujours être rouverte. **Confiance** : forte, moyenne ou faible. Elle porte sur toute la conclusion, lecture des textes comprise. **Lean** : « oui » veut dire qu'une partie du raisonnement est vérifiée, non que la lecture de Peirce le soit.

## Les multitudes
Combien d'individus, et comment les compare-t-on ?

| n° | question | statut | confiance | Lean |
|---|---|---|---|---|
| [E003](E003-ranger-les-multitudes.md) | Les multitudes abnumérables peuvent-elles être rangées en série linéaire ? | rouverte | moyenne | oui |
| [E004](E004-hypothese-du-continu.md) | Peirce a-t-il raison d'affirmer l'hypothèse du continu ? | close | forte | non (indépendant) |
| [E005](E005-trichotomie-et-bon-ordre.md) | La comparabilité des multitudes entraîne-t-elle le bon ordre ? Qui l'a prouvée ? | close | forte | non |
| [E006](E006-echelle-des-multitudes.md) | Y a-t-il seulement une multitude dénombrable de multitudes infinies ? | close | forte | oui |
| [E013](E013-reunir-toutes-les-multitudes.md) | Peut-on réunir toutes les multitudes en une collection qui égale ses sous-collections ? | close | forte | oui |

## Les parties
Première règle du continu parfait : toute partie a des parties.

| n° | question | statut | confiance | Lean |
|---|---|---|---|---|
| [E001](E001-continu-parfait-sans-points.md) | Un continu dont toute partie a des parties a-t-il des points ? | close | forte | oui |
| [E002](E002-boole-ou-heyting.md) | Les parties du continu obéissent-elles au tiers exclu ? | close | moyenne | oui |

## La connexion
Seconde règle : toute partie assez petite est reliée aux autres de la même façon.

| n° | question | statut | confiance | Lean |
|---|---|---|---|---|
| [E010](E010-mode-de-connexion.md) | Que veut dire « the same mode of immediate connection » ? | ouverte | moyenne | oui |
| [E012](E012-cohesion.md) | Une ligne qu'on ne peut pas couper : qu'est-ce que cela impose à ses points ? | close | moyenne | oui |

## L'identité, la possibilité et la vérité
Que sont des individus qui ne sont pas distincts ?

| n° | question | statut | confiance | Lean |
|---|---|---|---|---|
| [E008](E008-possible-et-non-construit.md) | Le possible de Peirce est-il le « pas encore construit » de Brouwer ? | ouverte | moyenne | oui |
| [E009](E009-individus-sans-identite.md) | Des individus ni identiques ni distincts : est-ce cohérent, et peut-on le modéliser ? | close | moyenne | oui |
| [E014](E014-au-point-limite.md) | Que vaut un énoncé au point limite ? | ouverte | moyenne | oui |

## Le cadre et la généralité
Dans quelles mathématiques pose-t-on la question, et que veut dire « prendre une relation en général » ?

| n° | question | statut | confiance | Lean |
|---|---|---|---|---|
| [E015](E015-quel-cadre.md) | Lean et Mathlib nous enferment-ils dans un cadre particulier ? | ouverte | moyenne | oui |
| [E016](E016-exactement-semblables.md) | Des points exactement semblables jusqu'à ce qu'on les marque : est-ce possible sans changer de logique ? | close | moyenne | oui |
| [E017](E017-loi-de-relation-en-general.md) | « Perfect generality of a law of relationship » : que veut dire chaque mot ? | ouverte | moyenne | oui |
| [E018](E018-regle-generale.md) | La règle générale de 1898 donne-t-elle la ligne ? | ouverte | moyenne | oui |
| [E019](E019-lignes-fermees.md) | Une surface est-elle une loi de relation entre ses lignes fermées ? | ouverte | moyenne | oui |

## L'esthétique et les qualités
Les qualités forment-elles un continu, et la réunion de plusieurs qualités en est-elle une ?

| n° | question | statut | confiance | Lean |
|---|---|---|---|---|
| [E020](E020-qualites-contraires.md) | Deux qualités contraires se rejoignent-elles à leur plus haut degré ? | ouverte | moyenne | oui |
| [E021](E021-reunions-de-qualites.md) | Toute réunion de qualités est-elle une qualité ? | ouverte | moyenne | oui |
| [E022](E022-possibles-ensemble.md) | Ce qui est possible un à un l'est-il ensemble ? | ouverte | moyenne | oui |

## La place et les modèles
Y a-t-il toujours de la place, et quelles lignes en ont ?

| n° | question | statut | confiance | Lean |
|---|---|---|---|---|
| [E007](E007-modele-de-vargas.md) | Le modèle de Vargas réalise-t-il la réflexivité du continu de Peirce ? | ouverte | moyenne | oui |
| [E011](E011-toujours-de-la-place.md) | Y a-t-il toujours de la place pour d'autres points ? | close | moyenne | oui |

## Questions en attente d'une enquête
La liste complète, avec un ordre de travail, est dans le [programme](../PROGRAMME.md). Les trois premières :
1. Le cube de Hilbert convient-il au continu des qualités possibles ? Il n'a pas de bord, et toute réunion fermée de ses points y a son point ([E020](E020-qualites-contraires.md), [E021](E021-reunions-de-qualites.md)).
2. Que serait une connexion immédiate sans points donnés ? C'est ce qui manque le plus à notre modèle.
3. La qualité d'un tout se réduit-elle à celles de ses parties ? C'est l'entrée choisie pour l'esthétique (EP 2:201).

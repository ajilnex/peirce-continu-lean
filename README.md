# Peirce, le continu et l'esthétique : essais dans Lean

Dépôt d'Aubin et de Claude. On y traduit des thèses de Peirce sur le continu en énoncés précis, et on les met à l'épreuve dans Lean 4, un logiciel qui contrôle chaque pas d'une démonstration. L'objet principal est la théorie mûre, de 1896 à 1909. La suite du travail porte sur son lien avec l'esthétique.

On garde tout : les preuves, les réfutations, les erreurs de Peirce et les nôtres.

## Par où commencer

| Pour savoir | Lire |
|---|---|
| ce que devient chaque intuition de Peirce une fois traduite | [CARTE.md](CARTE.md) |
| ce qu'on cherche, dans quel ordre, et ce qui nous donnerait tort | [PROGRAMME.md](PROGRAMME.md) |
| ce que veut dire un mot | [LEXIQUE.md](LEXIQUE.md) |
| le détail d'une question : textes, raisonnement, preuves, réserves | [enquetes/INDEX.md](enquetes/INDEX.md) |
| quels livres et articles sont utilisés | [BIBLIOGRAPHIE.md](BIBLIOGRAPHIE.md) |
| ce qui a été fait, jour par jour | [JOURNAL.md](JOURNAL.md) |
| comment on travaille | [enquetes/METHODE.md](enquetes/METHODE.md) |

## Où l'on en est

1. **Une ligne qu'on ne peut pas couper n'a pas que des points distincts.** Le tiers exclu ne vaut pas pour l'identité de ses points ([E012](enquetes/E012-cohesion.md)). En 1903, Peirce donnait cela comme l'une des deux issues possibles, l'autre étant que la ligne n'ait pas de points.
2. **Le nombre des points n'y suffit pas.** Une ligne peut avoir trop de points pour former un ensemble, et se couper quand même (E012). Peirce a cru le contraire vers 1897. Mais le nombre compte si la ligne est donnée d'avance comme une collection de points ([E016](enquetes/E016-exactement-semblables.md)).
3. **Ce sont les intermédiaires qui font tenir la ligne.** Il faut et il suffit que deux points quelconques soient reliés par une suite finie de points qui se confondent en partie, dans un temps d'un seul tenant ([E010](enquetes/E010-mode-de-connexion.md)).
4. **Deux demandes de Peirce sont compatibles à ce prix** : qu'il y ait toujours de la place sur la ligne, et qu'on ne puisse pas la couper. Avec des points distincts, elles se contredisent (E012).
5. **La réunion de toutes les multitudes n'est pas le continu.** L'argument de Peirce est fautif, mais la définition qu'il en tirait peut être réalisée autrement ([E013](enquetes/E013-reunir-toutes-les-multitudes.md)).
6. **La règle de vérité de nos modèles est chez Peirce.** Rien n'est vrai en un point sans l'être dans tout un voisinage. Ses tables à trois valeurs de 1909 ne rendent pas cette règle ([E014](enquetes/E014-au-point-limite.md)).
7. **Des individus sans identité absolue, même avec eux-mêmes : l'idée est cohérente.** Peirce le dit des idées en mai 1896. La perte des identités distinctes sur une ligne qu'on ne peut pas couper n'en dépend pas ([E009](enquetes/E009-individus-sans-identite.md)).
8. **Une règle générale suffit à donner la ligne.** « Continuity is nothing but perfect generality of a law of relationship », écrit Peirce en 1902. Prenons une règle qui dise la même chose de tous les groupes d'autant d'individus, et qu'aucune multitude n'épuise : elle range les individus en ligne. Si aucun ne fait exception, ils se disposent sur un anneau, comme Peirce l'annonce en 1898 ([E018](enquetes/E018-regle-generale.md)). C'est notre hypothèse directrice. Elle ne donne pas les surfaces.
9. **Mathlib est un cadre particulier, et on peut en sortir.** L'alternative de 1903 (pas de points donnés, ou des points sans tiers exclu) se démontre sans aucun axiome ([E015](enquetes/E015-quel-cadre.md)).
10. **Les lignes fermées d'une surface la déterminent.** Vers 1895, Peirce distingue les surfaces par la parité des rencontres entre leurs lignes fermées. Son critère est juste : sur la surface d'un anneau, trois lignes peuvent se couper deux à deux un nombre impair de fois, et jamais quatre ([E019](enquetes/E019-lignes-fermees.md)).
11. **Le continu des qualités possibles reçoit deux formes vers 1898.** Dans un manuscrit, Peirce le double, pour que deux qualités contraires ne se confondent pas à leur plus haut degré. Dans une conférence, il le garde simple. Chaque position a un prix, et nous le démontrons ([E020](enquetes/E020-qualites-contraires.md)).
12. **Tout ce qui est possible ne l'est pas ensemble, et l'on peut dire pourquoi.** Si le oui et le non s'excluent, toutes les réunions de qualités ne peuvent pas être données ([E021](enquetes/E021-reunions-de-qualites.md)). En 1904, Peirce place la limite à la multitude des nombres entiers. Il a raison, à une condition qu'il ne dit pas ([E022](enquetes/E022-possibles-ensemble.md)).

**Ce que cela ne montre pas.** Lean vérifie qu'une conclusion suit d'une traduction. Que la traduction soit fidèle à Peirce se discute sur les textes. Les modèles montrent qu'une idée est cohérente, non qu'elle est vraie du monde.

## Ce que contient le dépôt

- `PeirceLean/` : les preuves, rangées par thème.
  - `Multitudes/`, `Parties/`, `Connexion/`, `Identite/`, `Place/` correspondent aux parties de la carte.
  - `Vargas/` étudie le modèle de Francisco Vargas.
  - `Cadres/` compare plusieurs cadres mathématiques, et traite de la loi prise en général.
  - `Outils/` contient des lemmes généraux.
- `enquetes/` : une enquête par question.
- `scripts/` : les contrôles. À chaque envoi, GitHub vérifie la forme des textes et leurs liens, puis toutes les preuves. Il vérifie aussi qu'aucune preuve n'ajoute d'axiome aux trois que Lean admet d'ordinaire.

## Citations

Peirce est cité en anglais, avec la référence usuelle des chercheurs (CP, EP, NEM, PMSW, RLT, MS) et un lien vers le passage. Les liens ouvrent une bibliothèque de travail dont l'accès est réservé. Les sigles sont expliqués dans la [bibliographie](BIBLIOGRAPHIE.md).

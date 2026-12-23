# Méthode des enquêtes

Le dépôt est une enquête au sens de Peirce : on ne vise pas des résultats définitifs, mais une connaissance qui se corrige. Chaque conclusion reste révisable. Elle doit donc montrer **sur quoi elle repose**, pour qu'une enquête future puisse s'appuyer sur elle ou la défaire.

## Unité de travail : l'enquête

Une enquête est un fichier `enquetes/ENNN-titre.md`. Elle porte sur une seule question précise. Elle contient, dans cet ordre, les sections suivantes. Le script `scripts/verifier_enquetes.py` contrôle leur présence à chaque envoi.

1. `## Question` : la question, posée de façon qu'on puisse y répondre par oui, non ou « indécidable dans tel cadre ».
2. `## Statut` : une ligne `Statut : X — confiance : Y`, avec :
   - X parmi `ouverte`, `close`, `rouverte`, `abandonnée` ;
   - Y parmi `forte`, `moyenne`, `faible`.
   Une enquête close peut toujours être rouverte.
3. `## Textes` : les passages de Peirce sur lesquels on s'appuie. On cite en anglais, brièvement, avec la référence canonique et un lien vers le passage.
4. `## Littérature secondaire` : ce que disent les spécialistes, avec la même exigence de référence. On distingue ce qu'ils démontrent de ce qu'ils affirment.
5. `## Raisonnement` : les étapes qui mènent des textes à la conclusion. On définit les termes, et on cherche les différences avant les rapprochements.
6. `## Conclusion` : la réponse, avec sa portée exacte : dans quel cadre, sous quelles hypothèses.
7. `## Preuves Lean` : la liste des théorèmes qui vérifient une partie du raisonnement, au format ``- `PeirceLean/Fichier.lean` : `nom_du_theoreme` ``, ou la mention `aucune` avec la raison. Le script vérifie que chaque théorème cité existe.
8. `## Ce qui ferait réviser` : quel texte, quel contre-exemple ou quelle preuve renverserait la conclusion. C'est la clause de faillibilité.
9. `## Historique` : les changements datés (ouverture, révision, réouverture), avec leur raison. On n'efface rien : on ajoute.

Les autres sections sont libres : différences, questions ouvertes, pistes.

## Règles

- **Rien ne se perd.** Une erreur, la nôtre ou celle de Peirce, est consignée avec sa correction. Les essais Lean qui ont échoué restent dans l'historique git, et on ne réécrit jamais un historique déjà publié.
- **Une conclusion s'appuie sur des pièces.** Chaque affirmation sur un texte renvoie au passage. Chaque affirmation mathématique est soit prouvée dans Lean, soit marquée « non vérifiée » avec la référence de sa preuve publiée.
- **On vérifie la date d'un texte** dans une édition récente. Celles des *Collected Papers* sont parfois fausses : CP 4.647-681 y est daté de 1909 environ, alors que le manuscrit est de l'automne 1907 ([E004](E004-hypothese-du-continu.md)).
- **On distingue trois choses** : ce que dit Peirce, ce que disent les commentateurs, ce que Lean établit.
- **On cherche le cadre avant de traduire.** Mathlib a ses propres choix ([E015](E015-quel-cadre.md)). Une enquête dit dans quel cadre elle se place, pourquoi, et ce que son résultat devient ailleurs. Quand c'est possible, on démontre aussi la version la plus générale.
- **On dit d'où vient une hypothèse.** Elle peut venir d'un texte de Peirce, d'un commentateur, ou d'une idée d'un grand mathématicien. Peirce tient que l'esprit humain devine mieux que le hasard, et il renvoie à Galilée et au *lume naturale* ([RLT 111](https://rayons.kenoseme.fr/lire/Peirce1992Reasoning?page=125&passage=of%20reasoning%20tries%20what%20il%20lume%20naturale%2C%20which%20lit%20the%20footsteps%20of%20Galileo%2C%20can%20do.%20It%20is%20really%20an%20appeal)). Une telle idée est donc bonne à prendre. Mais elle ne prouve rien : on dit de qui elle vient, on la traduit, puis on la met à l'épreuve.
- **On fait plaider contre soi.** Avant de garder une hypothèse, on fait chercher par une lecture séparée tous les textes qui l'interdisent.
- **Les enquêtes se citent entre elles** (« voir E002 »). Une enquête qui en rouvre une autre le dit dans les deux historiques.
- **Chaque texte du dépôt a son rôle.**
  - L'**index** (`enquetes/INDEX.md`) donne l'état de toutes les enquêtes.
  - La **carte** (`CARTE.md`) donne un verdict par intuition de Peirce. Elle ne contient rien qui ne soit établi dans une enquête.
  - Le **programme** (`PROGRAMME.md`) dit ce qu'on cherche, dans quel ordre, et ce qui ferait tomber l'hypothèse directrice.
  - Le **lexique** (`LEXIQUE.md`) fixe le sens des mots. La **bibliographie** (`BIBLIOGRAPHIE.md`) liste les ouvrages.
  - Le **journal** (`JOURNAL.md`) garde la chronologie des séances.
- **Un résultat se reporte partout où il compte** : l'enquête d'abord, puis l'index et la carte, puis le programme s'il touche un problème ou l'hypothèse directrice.
- **Les contrôles automatiques** portent sur la forme : sections, statuts, noms des théorèmes, liens, pages. Ils ne disent rien de la justesse d'une lecture.

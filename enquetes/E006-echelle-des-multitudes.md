# E006 — Y a-t-il seulement une multitude dénombrable de multitudes infinies ?

## Question
Peirce écrit en 1908 qu'il y a « a denumeral multitude of distinctly greater multitudes ». Veut-il dire seulement la série 2^ℵ₀, 2^(2^ℵ₀)…, ou bien toutes les multitudes plus grandes que ℵ₀ ? Et dans ce second cas, est-ce vrai ?

## Statut
Statut : close — confiance : forte

## Textes
- [PMSW 218](https://rayons.kenoseme.fr/lire/Peirce2010Philosophy?page=263&passage=of%20all%20infinite%20multitudes%2C%20while%20there%20is%20a%20denumeral%20multitude%20of%20distinctly%20greater%20multitudes%2C%20as%20is%20now%2C%20on%20all%20hands).
- [CP 3.550](https://rayons.kenoseme.fr/lire/Peirce1933Collected?page=364&passage=we%20obtain%20the%20entire%20scale%20of%20collectional%20quantity%2C%20which%20we%20find%20to%20consist%20of%20two%20equal%20parts) (1897) : l'échelle complète des quantités collectives se compose de deux parties de même multitude de degrés, l'une finie, l'autre infinie. Il y a donc autant de degrés infinis que de degrés finis : une infinité dénombrable.
- CP 4.218 (1897) : réunir une collection de chaque multitude de la série ne donne plus une multitude discrète ([Myrvold 1995, p. 515](https://rayons.kenoseme.fr/lire/Myrvold1995Peirce?page=9&passage=But%20this%20aggregate%20is%20no%20longer%20a%20discrete%20multitude)).
- [CP 4.654](https://rayons.kenoseme.fr/lire/Peirce1933Collected?page=1019&passage=It%20has%20two%20denumeral%20series%20of%20absolute%20grades) (octobre-novembre 1907, manuscrit 200) : la multitude a « two denumeral series of absolute grades », l'une finie, l'autre abnumérable.
- [CP 4.656](https://rayons.kenoseme.fr/lire/Peirce1933Collected?page=1020&passage=nor%2C%20which%20is%20more%20important%2C%20that%20there%20is%20no%20multitude%20greater%20than%20all%20the%20abnumerable%20multitudes.) (même manuscrit) : on n'a pas non plus démontré exactement, « which is more important, that there is no multitude greater than all the abnumerable multitudes ».
- [CP 4.674](https://rayons.kenoseme.fr/lire/Peirce1933Collected?page=1036&passage=There%20is%20no%20multitude%20greater%20than%20the%20finitely-abnumerable%20multitudes.%20Consequently%2C%20the%20total%20multitude%20of%20possible%20multitudes%20is%20denumeral.) (même manuscrit) : « There is no multitude greater than the finitely-abnumerable multitudes. » La multitude des multitudes possibles est donc dénombrable.

## Littérature secondaire
- Myrvold : selon Peirce, ce sont là tous les cardinaux transfinis, et aucun cardinal n'est plus grand que tous ([Myrvold 1995, p. 514](https://rayons.kenoseme.fr/lire/Myrvold1995Peirce?page=8&passage=but%20also%20that%20there%20is%20no%20cardinal%20greater%20than%20all%20of%20them)).
- Myrvold montre aussi une erreur sur les ordinaux : Peirce croit qu'une exponentiation de plus après une infinité dénombrable d'exponentiations ne change rien ([Myrvold 1995, p. 516](https://rayons.kenoseme.fr/lire/Myrvold1995Peirce?page=10&passage=Here%20we%20see%20an%20illustration%20of%20the%20fact%20that%20Peirce%2C%20at%20this%20point%2C%20is%20still%20uncom)).

## Raisonnement
1. **Lecture.** En 1897, Peirce tient la série pour l'échelle complète (CP 3.550, lu par Myrvold). À l'automne 1907, il l'expose encore ainsi (CP 4.654, CP 4.674). « Distinctly greater » désigne donc toutes les multitudes plus grandes. C'est la seconde lecture.
2. **Ce qu'en dit ZFC.** L'axiome de remplacement permet de réunir un ensemble de chaque taille ℶ_n. On obtient ℶ_ω, plus grand que tous les ℶ_n, puis ℶ_{ω+1}, et ainsi de suite. Il y a plus de tailles infinies qu'aucun ensemble n'en peut compter.
3. **Où se situe le désaccord.** Peirce refuse que la réunion forme une multitude discrète : elle est pour lui supermultitudinaire, c'est-à-dire déjà continue. Le désaccord porte donc sur un axiome, le remplacement, et pas seulement sur un calcul.
4. **Un univers où Peirce a raison.** Prenons un univers qui ne va pas plus loin que V_{ω+ω} : on y part de l'infini dénombrable et on y prend « toutes les parties de » autant de fois qu'on veut, mais un nombre fini de fois. C'est un modèle de la théorie de Zermelo de 1908, sans remplacement. Supposons aussi l'hypothèse du continu généralisée, que Peirce admet (E004). Alors toute multitude infinie de cet univers est un barreau de son échelle, et tous les barreaux y sont. C'est démontré (`echelle_complete_chez_Zermelo`, `barreaux_presents`).
5. **Peirce sait qu'une preuve manque.** À l'automne 1907, il note qu'on n'a jamais exactement démontré qu'aucune multitude ne dépasse toutes les autres, et il juge ce point plus important que l'hypothèse du continu (CP 4.656). Plus loin dans le même manuscrit, il l'affirme pourtant. Ce serait un corollaire de sa preuve que 2^x dépasse toujours x (CP 4.674). Il ne dit pas comment. Nous supposons qu'il reprend l'argument du manuscrit 28 : après une infinité dénombrable d'opérations, une opération de plus n'ajouterait rien. Cet argument est fautif ([E013](E013-reunir-toutes-les-multitudes.md)).

## Conclusion
Peirce parle de toutes les multitudes. Dans ZFC, son affirmation est **fausse**, et Lean le confirme : ℶ_ω dépasse chacun des barreaux. Dans l'univers de Zermelo qui s'arrête à V_{ω+ω}, et sous l'hypothèse du continu généralisée, elle est **vraie**, et Lean le confirme aussi. L'erreur est donc relative à un axiome, le remplacement, qui n'a été ajouté à ceux de Zermelo que dans les années 1920.

Reste l'argument par lequel Peirce identifie cet « au-delà » au continu. Il est examiné à part, et il est fautif : voir [E013](E013-reunir-toutes-les-multitudes.md).

## Preuves Lean
- `PeirceLean/Multitudes/Cardinaux.lean` : `echelle_de_peirce_depassee`
- `PeirceLean/Multitudes/Echelle.lean` : `echelle_complete`
- `PeirceLean/Multitudes/Echelle.lean` : `echelle_complete_chez_Zermelo`
- `PeirceLean/Multitudes/Echelle.lean` : `barreaux_presents`

## Ce qui ferait réviser
- Un texte de 1900-1908 où Peirce admet des multitudes au-delà de la série dénombrable. La première lecture redeviendrait possible. CP 4.656 n'en est pas un : Peirce y dit seulement que leur absence n'est pas démontrée.
- Un texte où Peirce admet qu'on réunisse une multitude de chaque barreau en une nouvelle multitude discrète. Il aurait alors le remplacement, et l'étape 4 ne le défendrait plus.

## Historique
- 2026-12-20 : ouverte (entrée 10 du journal) puis close. Mon cours du même jour par courriel donnait déjà la seconde lecture, sans preuve ; elle est maintenant appuyée sur CP 3.550 et sur Myrvold.
- 2026-12-23 : la conjecture de l'étape 4 est démontrée ; la confiance passe de moyenne à forte. L'argument de la réunion est renvoyé à E013. Pages de Myrvold corrigées : les numéros de page donnés dans les liens étaient ceux du fichier, non ceux du livre imprimé.
- 2026-12-23 : textes de l'automne 1907 ajoutés (étapes 1 et 5). Peirce savait qu'une preuve manquait.

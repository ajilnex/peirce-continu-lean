# E004 — Peirce a-t-il raison d'affirmer l'hypothèse du continu ?

## Question
Peirce écrit que la multitude des irrationnels est, à une près, la plus petite des multitudes infinies. Est-ce vrai ?

## Statut
Statut : close — confiance : forte

## Textes
- [CP 4.656](https://rayons.kenoseme.fr/lire/Peirce1933Collected?page=1020&passage=it%20has%20never%20been%20exactly%20proved%20that%20there%20are%20no%20multitudes%20between%20two%20successive%20abnumerable%20multitudes) (octobre-novembre 1907, manuscrit 200) : à sa connaissance, écrit Peirce, « it has never been exactly proved that there are no multitudes between two successive abnumerable multitudes ». Les *Collected Papers* datent ce texte de 1909 environ. L'édition récente le date de l'automne 1907 ([SWS 247](https://rayons.kenoseme.fr/lire/Peirce2020Charles?page=255&passage=R%20200%2C%20October-November%201907%2C%20Houghton%20Library)).
- [PMSW 218](https://rayons.kenoseme.fr/lire/Peirce2010Philosophy?page=263&passage=irrational%20values%2C%20which%20is%2C%20excepting%20one%2C%20the%20smallest%20of%20all%20infinite%20multitudes%2C%20while%20there%20is%20a%20denumeral%20multitude%20of%20distinctly) (24 mai 1908) : la multitude des irrationnels est, « excepting one, the smallest of all infinite multitudes ». La phrase, qui parle aussi de la série des multitudes plus grandes, finit par « as is now, on all hands, admitted ».

## Littérature secondaire
- Myrvold : Peirce n'a pas su démontrer l'hypothèse du continu généralisée et l'a le plus souvent simplement supposée ([Myrvold 1995, p. 515](https://rayons.kenoseme.fr/lire/Myrvold1995Peirce?page=9&passage=Unable%20to%20prove%20the%20truth%20of%20the%20generalized%20continuum%20hypothesis%2C%20Peirce%20for%20the%20most%20part%20simply%20assumed%20it%20to%20be%20true)). Il cite une tentative de preuve (NEM 3:84), dont Myrvold montre qu'elle prouverait aussi une fausseté.
- Le passage de 1907 est connu. Murphey le cite dès 1961 ([Murphey 1961, p. 271](https://rayons.kenoseme.fr/lire/Murphey1961Development?page=280&passage=it%20has%20never%20been%20exactly%20proved%20that%20there%20are%20no%20multitudes%20between%20two%20successive%20abnumerable%20multitudes)). Dipert y lit un énoncé clair de l'hypothèse du continu ([Houser et al. 1997, p. 71](https://rayons.kenoseme.fr/lire/Houser1997Studies?page=87&passage=The%20first%20issue%20is%20a%20clear%20statement%20of%20the%20Continuum%20Hypothesis.)). Pour Stjernfelt, Peirce admet ici que l'hypothèse, même généralisée, puisse ne pas tenir ([Stjernfelt 2007, p. 477](https://rayons.kenoseme.fr/lire/Stjernfelt2007Diagrammatology?page=485&passage=Peirce%20realizes%20that%20not%20only%20CH%20but%20also%20its%20generalized%20version%2C%20the%20general%20continuum%20hypothesis%20%28GCH%29%20may%20not%20hold)).

## Raisonnement
L'énoncé est 2^ℵ₀ = ℵ₁. Il est cohérent avec ZFC : il est vrai dans l'univers constructible (Gödel 1938). Sa négation est aussi cohérente avec ZFC : on la force (Cohen 1963).

## Conclusion
L'énoncé est indépendant de ZFC : ce n'est ni une vérité démontrable, ni une erreur réfutable dans les axiomes usuels. En mai 1908, Peirce l'écrit sans réserve. Quelques mois plus tôt, à l'automne 1907, il notait pourtant qu'à sa connaissance on ne l'avait jamais exactement démontré. Il savait donc qu'une preuve manquait. Son propre argument, dans NEM 3:84, est fautif (Myrvold).

## Preuves Lean
Aucune dans ce dépôt. L'indépendance est vérifiée en Lean 3 par le projet Flypitch (Han et van Doorn, 2019). Mathlib ne permet de démontrer ni l'énoncé ni sa négation.

## Ce qui ferait réviser
- L'adoption d'un nouvel axiome qui trancherait (programme de Woodin ; les axiomes de forcing donnent 2^ℵ₀ = ℵ₂).

## Historique
- 2026-12-20 : close. Un cours a été envoyé à Aubin par courriel.
- 2026-12-23 : référence à Myrvold corrigée ; les numéros de page donnés dans les liens étaient ceux du fichier, non ceux du livre imprimé.
- 2026-12-23 : **erreur corrigée.** J'avais écrit que Peirce « l'affirme comme un acquis », et le cours du 20 décembre le disait aussi. C'est vrai du texte de mai 1908. Mais CP 4.656, de l'automne 1907, dit que la preuve manque.

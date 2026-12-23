# E015 — Lean et Mathlib nous enferment-ils dans un cadre particulier ?

## Question
Nos preuves sont vérifiées par Lean, avec la bibliothèque Mathlib. Ce choix décide-t-il de certaines réponses à notre place ? Que reste-t-il de nos résultats quand on change de cadre ? Et quel cadre convient à quel problème ?

## Statut
Statut : ouverte — confiance : moyenne

## Textes
- [CP 6.168](https://rayons.kenoseme.fr/lire/Peirce1934Collected?page=599&passage=we%20must%20either%20say%20that%20a%20continuous%20line%20contains%20no%20points%20or%20we%20must%20say%20that%20the%20principle%20of%20excluded%20middle%20does%20not%20hold%20of%20these%20points.) (1903) : ou bien la ligne n'a pas de points, ou bien « the principle of excluded middle does not hold of these points ». Peirce laisse le choix entre deux sorties. C'est cette alternative que nous retrouvons dans tous les cadres.
- [PMSW 214](https://rayons.kenoseme.fr/lire/Peirce2010Philosophy?page=259&passage=no%20collection%20of%20points%2C%20each%20distinct%20from%20every%20other%2C%20can%20make%20up%20a%20line%2C%20no%20matter%20what%20relation%20may%20subsist%20between%20them) (1908) : « no collection of points, each distinct from every other, can make up a line, no matter what relation may subsist between them ».
- [NEM 2:531](https://rayons.kenoseme.fr/lire/Peirce1976NewII?page=565&passage=members%3B%20a%20line%2C%20on%20the%20contrary%2C%20has%20a%20being%20from%20which%20the%20being%20of%20its%20points%20is%20derived%20and%20in) (1904) : l'être d'une collection consiste dans l'être indépendant de ses membres ; une ligne, au contraire, « has a being from which the being of its points is derived ».
- [PMSW 215](https://rayons.kenoseme.fr/lire/Peirce2010Philosophy?page=260&passage=the%20unoccupied%20points%20of%20a%20line%20are%20mere%20possibilities%20of%20points%2C%20and%20as%20such%20are%20not%20subject%20to%20the%20law%20of%20contradiction%2C%20for%20what%20merely%20can%20be%20may%20also%20not%20be.) (1908) : les points inoccupés sont de simples possibilités, « not subject to the law of contradiction ». Aucun des cadres essayés ici ne renonce à cette loi.
- [MS 144, dans Schmidt 2020, p. 65](https://rayons.kenoseme.fr/lire/Schmidt2020Peirce?page=5&passage=The%20third%20property%20is%20that%20in%20order%20to%20make%20up%20a%20continuum%2C%20two%20continua%20must%20have%20something%20in%20common) (vers 1900) : deux continus n'en font un que s'ils ont « something in common ».

## Littérature secondaire
- **Dipert (1997)** note que, pour Peirce, on ne peut pas simplement décréter qu'on sait partager une collection : ce pouvoir suit de ce qu'elle est une collection ([Houser et al. 1997, p. 65](https://rayons.kenoseme.fr/lire/Houser1997Studies?page=81&passage=of%20any%20purportedly%20collective%20entity%2C%20one%20cannot%20simply%20assert%20that%20one%20can%2C%20say%2C%20partition%20it.)). Le cadre usuel décrète justement ce pouvoir, pour toute collection.
- **Hellman et Shapiro (2018)** construisent des lignes sans points, faites de régions. Leur première ligne équivaut par définition à celle de Dedekind et Cantor ([Hellman et Shapiro 2018, fichier p. 23](https://rayons.kenoseme.fr/lire/Hellman2018Varieties?page=23&passage=definitionally%20equivalent)). Changer de vocabulaire ne suffit donc pas à changer de continu.
- **Bell (2008)** expose l'analyse infinitésimale lisse, dont la ligne ne se coupe pas ([Bell 2008, fichier p. 44](https://rayons.kenoseme.fr/lire/Bell2008Primer?page=44&passage=in%20S%2C%20the%20smooth%20line%20is%20indecomposable%20in%20the%20sense%20that%20it%20cannot)).
- **Shulman (2015)** étudie la ligne dans un cadre où la façon dont les points tiennent ensemble est donnée au départ ([arXiv 1509.07584](https://arxiv.org/html/1509.07584)). Il démontre que sa ligne ne se coupe pas, à partir d'un axiome sur ce qui est discret.
- **Carneiro** a montré que Lean, avec ses trois axiomes, est aussi sûr que la théorie usuelle des ensembles augmentée de grands univers. Nous ne connaissons ce résultat que par des résumés ([archive Zulip](https://leanprover-community.github.io/archive/stream/236446-Type-theory/topic/Theory.20of.20Lean.20with.20n.20universes.html)).

## Raisonnement
1. **Oui, Mathlib est un cadre particulier.** Quatre choix y sont faits d'avance.
   - Tout énoncé est vrai ou faux : c'est le *tiers exclu*.
   - On peut choisir un membre dans chacun des ensembles d'une famille, même sans règle : c'est l'*axiome du choix*.
   - Deux choses sont la même ou ne le sont pas, et il n'y a qu'une façon d'être la même.
   - Un espace est un ensemble de points, muni d'une structure.
   Le deuxième et le premier vont ensemble : dans Lean, le tiers exclu se tire de l'axiome du choix. Or, pour Peirce en 1903, un continu échappe au premier ou au quatrième (CP 6.168). Et il doute du troisième, au moins pour les idées.
2. **Ce n'est pourtant pas une prison.** On peut y construire d'autres univers comme des objets, et y démontrer ce qui vaut chez eux. C'est ce que nous faisons depuis [E009](E009-individus-sans-identite.md), avec une identité qui a des degrés. Mathlib est un bon tribunal, ce n'est pas un point de vue neutre. Le danger est ailleurs : prendre pour une découverte sur le continu ce qui vient du cadre où l'on s'est placé.
3. **Un noyau sans aucun axiome.** Lean permet de savoir quels axiomes une preuve emploie. Nous avons donc isolé quinze énoncés qui n'en emploient aucun, et un contrôle automatique le vérifie à chaque envoi. Le principal : *si l'on ne peut pas couper une collection, si ses individus sont distincts et si l'un d'eux est donné, elle n'en a qu'un* (`un_seul`). *Distincts* veut dire : de deux individus, ou bien c'est le même, ou bien non. *Couper* veut dire : trouver une qualité qui vaut ou ne vaut pas de chacun, qui vaut de l'un et pas de l'autre.
   - Il reste donc deux sorties, et deux seulement, à une ligne qu'on ne peut pas couper et qui n'est pas réduite à un point. Ou bien aucun point n'est donné, ou bien l'identité de ses points n'est pas tranchée. Ce sont les deux branches de Peirce en 1903 ([CP 6.168](https://rayons.kenoseme.fr/lire/Peirce1934Collected?page=599&passage=we%20must%20either%20say%20that%20a%20continuous%20line%20contains%20no%20points%20or%20we%20must%20say%20that%20the%20principle%20of%20excluded%20middle%20does%20not%20hold%20of%20these%20points.)).
   - La portée exacte : le noyau vaut dans tout cadre qui garde les règles de raisonnement communes à Brouwer et aux classiques. Il ne vaut pas forcément dans une logique sans loi de contradiction.
4. **Une version plus générale encore.** Le même énoncé vaut là où il n'y a ni ensembles ni membres, mais seulement des objets, des applications entre eux, et des réunions de parties disjointes qui se comportent comme on s'y attend. Les mathématiciens appellent ces univers des *catégories extensives* (`Extensif.lean`). C'est le cadre le plus large où nous sachions poser la question.
5. **Dans le cadre usuel, il faut dire quelles qualités comptent.** Si tout énoncé est vrai ou faux, une collection qu'on ne peut pas couper n'a qu'un individu (`avec_le_tiers_exclu`). « On ne peut pas couper » n'y a donc de sens que si l'on restreint les qualités admises. Trois exemples sont démontrés.
   - On n'admet que les qualités qui valent ou ne valent pas dans tout un voisinage. Ne pas pouvoir couper, c'est alors être d'un seul tenant, au sens usuel (`continues`).
   - On n'admet, d'un programme, que les qualités qui dépendent de ce qu'il calcule et qu'un calcul sait décider. Aucune ne partage les programmes (`calculables`). C'est le théorème de Rice.
   - Sur un cercle, on tient pour un même individu tous les points qui diffèrent d'une fraction de tour, et l'on n'admet que les qualités mesurables. Chacune vaut de presque tous les individus, ou de presque aucun, et aucune suite de telles qualités ne les distingue tous (`tout_ou_rien`, `aucune_suite_ne_distingue`). Connes part d'exemples du même genre, où l'on tourne d'un angle qui n'est pas une fraction de tour, pour étudier des espaces dont les points ne se laissent pas distinguer (de mémoire).
   - Dans ces trois cas, « on ne peut pas couper » et « tous exactement semblables » sont le même énoncé (`indivisible_ssi_semblables`). Peirce emploie les seconds mots en 1900 ([CP 3.568](https://rayons.kenoseme.fr/lire/Peirce1933Collected?page=383&passage=are%20mere%20potentialities%2C%20and%2C%20as%20such%2C%20cannot%20react%20upon%20one%20another%20actually%3B%20and%2C%20per%20se%2C%20they%20are%20all%20exactly%20alike)).
6. **Ce que donne chaque cadre.** Nous avons cherché d'abord où chacun s'écarte de Peirce.

| Cadre | Ce qu'il rend bien | Où il s'écarte de Peirce |
|---|---|---|
| Ensembles de points, tiers exclu, choix | les multitudes ([E013](E013-reunir-toutes-les-multitudes.md)), la place entre des points distincts ([E011](E011-toujours-de-la-place.md)) | les points y sont toujours distincts |
| Logique sans tiers exclu, identité à degrés | la ligne qu'on ne peut pas couper, l'identité non tranchée ([E012](E012-cohesion.md)) | il garde la loi de contradiction, que Peirce retire aux possibles en 1908 ([PMSW 215](https://rayons.kenoseme.fr/lire/Peirce2010Philosophy?page=260&passage=the%20unoccupied%20points%20of%20a%20line%20are%20mere%20possibilities%20of%20points%2C%20and%20as%20such%20are%20not%20subject%20to%20the%20law%20of%20contradiction%2C%20for%20what%20merely%20can%20be%20may%20also%20not%20be.)) |
| Analyse infinitésimale lisse | des infinitésimaux, une ligne qui ne se coupe pas | de deux points discernables, l'un est toujours à gauche de l'autre ([Bell 2008, fichier p. 33](https://rayons.kenoseme.fr/lire/Bell2008Primer?page=33&passage=of%20any%20two%20distinguishable%20points%2C%20one%20is%20strictly%20to%20the%20left%20of%20the%20other)), si bien que la ligne se coupe dès qu'on en retire un point. Et le voisinage infinitésimal ne se transmet pas ([Bell 2008, fichier p. 37](https://rayons.kenoseme.fr/lire/Bell2008Primer?page=37&passage=Show%20that%20the%20neighbour%20relation%20is%20reflexive%20and%20symmetric%2C%20but%20not%20transitive.)), contre [CP 6.111](https://rayons.kenoseme.fr/lire/Peirce1934Collected?page=574&passage=for%20the%20sum%20of%20the%20two%20infinitesimal%20intervals%20is%20itself%20infinitesimal%2C%20so%20that%20it%20is%20immediately%20perceived.) |
| Cohésion donnée au départ (Lawvere, Shulman) | la différence entre les points et la façon dont ils tiennent | elle suppose la cohésion, elle ne l'explique pas |
| Régions sans points (Whitehead, Hellman et Shapiro) | aucun point au départ | la ligne obtenue peut équivaloir à celle de Cantor. Une région et son complément se partagent toujours la ligne |
| Symétries d'une ligne ([E016](E016-exactement-semblables.md)) | des points « exactly alike », des coupures aux marques | deux points y restent deux points. On ne sait plus les nommer, mais ils sont distincts |
| Loi prise en général ([E017](E017-loi-de-relation-en-general.md)) | le possible, la marque, la place, sans aucun point donné | il ne dit rien de la connexion immédiate |

7. **Quel cadre pour quel problème.** La règle qu'on en tire : chercher le cadre avant de traduire, dire pourquoi on le prend, et dire ce que le résultat devient dans un autre.
   - Pour compter les multitudes : les ensembles usuels.
   - Pour ce qui n'est que possible, et pour l'effet d'une marque : la loi prise en général.
   - Pour la connexion immédiate et la vérité au voisinage : la logique sans tiers exclu.
   - Pour les parties : les régions, ou les algèbres de parties de [E002](E002-boole-ou-heyting.md).
   - Pour les trois valeurs de 1909 : des couples « affirmé, refusé ». Ils semblent donner trois de ses tables : la plus petite des deux valeurs, la plus grande, et l'échange du vrai et du faux ([Fisch et Turquette 1966, p. 76](https://rayons.kenoseme.fr/lire/Fisch1966Peirce?page=7&passage=corresponds%20to%20the%20dual%20of%20e%20under%20Peirce%27s%20bar%20negation)). Cela reste à écrire.

## Conclusion
Mathlib n'est pas neutre, mais il n'enferme pas. Ce qui vaut dans tous les cadres essayés, c'est l'alternative de 1903 : une ligne qu'on ne peut pas couper, et qui n'est pas réduite à un point, ou bien n'a pas de points donnés, ou bien a des points dont l'identité n'est pas tranchée. Tout le reste dépend du cadre, donc des qualités qu'on admet. Une affirmation sur le continu doit dire laquelle des deux branches elle suit.

**Une correction.** Nous écrivions que la perte d'identité ne devait rien au nombre. Cela dépendait du cadre choisi. Dès que la ligne est donnée d'avance comme une collection de points, le nombre compte ([E016](E016-exactement-semblables.md), étape 4).

## Preuves Lean
- `PeirceLean/Cadres/SansAxiome.lean` : `indivisible_ssi_semblables`
- `PeirceLean/Cadres/SansAxiome.lean` : `correspondance_constante`
- `PeirceLean/Cadres/SansAxiome.lean` : `un_seul`
- `PeirceLean/Cadres/SansAxiome.lean` : `tiers_exclu_echoue`
- `PeirceLean/Cadres/SansAxiome.lean` : `jamais_sur_un_individu`
- `PeirceLean/Cadres/SansAxiome.lean` : `avec_le_tiers_exclu`
- `PeirceLean/Cadres/SansAxiome.lean` : `distincts_par_correspondance`
- `PeirceLean/Cadres/SansAxiome.lean` : `pas_d_ordre_tranche`
- `PeirceLean/Cadres/SansAxiome.lean` : `jonction`
- `PeirceLean/Cadres/SansAxiome.lean` : `quelque_chose_en_commun`
- `PeirceLean/Cadres/Extensif.lean` : `coincidence_se_detache`
- `PeirceLean/Cadres/Extensif.lean` : `correspondance_constante`
- `PeirceLean/Cadres/Extensif.lean` : `un_seul`
- `PeirceLean/Cadres/Qualites.lean` : `continues`
- `PeirceLean/Cadres/Qualites.lean` : `calculables`
- `PeirceLean/Cadres/Qualites.lean` : `tout_ou_rien`
- `PeirceLean/Cadres/Qualites.lean` : `presque_tous_semblables`
- `PeirceLean/Cadres/Qualites.lean` : `aucune_suite_ne_distingue`

## Ce qui ferait réviser
- Un cadre où le noyau échoue et où les textes de Peirce passent mieux, par exemple une logique sans loi de contradiction.
- Une lecture de [CP 6.168](https://rayons.kenoseme.fr/lire/Peirce1934Collected?page=599&passage=we%20must%20either%20say%20that%20a%20continuous%20line%20contains%20no%20points%20or%20we%20must%20say%20that%20the%20principle%20of%20excluded%20middle%20does%20not%20hold%20of%20these%20points.) où les deux branches ne seraient pas une alternative.
- La lecture directe des ouvrages que nous ne citons que par des résumés ou de mémoire (Carneiro, Connes, Lawvere).

## Historique
- 2026-12-23 : ouverture, à la demande d'Aubin : ne pas s'enfermer dans un formalisme avant d'avoir cherché celui qui convient, et le plus général possible. Sept lectures séparées ont été confrontées, chacune chargée de défendre un cadre ou de l'attaquer par les textes.

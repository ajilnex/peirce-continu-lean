# Programme de recherche

## Le but
En mai 1896, Peirce écrit que l'univers dont on parle peut être continu, et non fait d'individus séparés. Il ajoute : « But the logic of continuous universes awaits investigation. » ([CP 2.339](https://rayons.kenoseme.fr/lire/Peirce1931CollectedVolumes?page=622&passage=But%20the%20logic%20of%20continuous%20universes%20awaits%20investigation.)) C'est cette logique que nous cherchons. Peirce affirme ensuite beaucoup sur le continu, et démontre peu. En mai 1908, il renonce même à développer en entier sa dernière définition ([PMSW 215](https://rayons.kenoseme.fr/lire/Peirce2010Philosophy?page=260&passage=This%20manifestly%20vague%20statement%20will%20more%20clearly%20convey%20my%20idea%20%28though%20less%20distinctly%2C%29%20than%20the%20elaborate%20full%20explication%20of%20it%20could.)). Nous demandons :
1. si ses thèses tiennent ensemble, une fois traduites avec précision ;
2. ce qu'elles exigent de la logique, et de l'identité des individus ;
3. ce que cette théorie peut apprendre à l'esthétique, où Peirce définit ce qui est bon par la qualité d'un tout.

Lean vérifie qu'une conclusion suit d'une traduction. Il ne dit pas si la traduction est fidèle. Cela se juge sur les textes, et chaque [enquête](enquetes/INDEX.md) dit ce qui la ferait réviser. Les résultats obtenus sont dans la [carte](CARTE.md), et les définitions dans le [lexique](LEXIQUE.md).

## L'hypothèse directrice
**Un continu est ce qu'on ne peut pas couper. C'est cette impossibilité, et non le nombre, qui retire aux individus leur identité distincte.**

*Couper*, c'est répartir tous les individus en deux groupes non vides, sans reste et sans partage.

**Ce qui l'appuie.**
- Si une ligne ne peut pas être coupée, ses points ne sont pas tous distincts, et le tiers exclu ne vaut pas pour leur identité (démontré, [E012](enquetes/E012-cohesion.md)).
- Le nombre n'y suffit pas. Il existe une ligne qui a trop de points pour former un ensemble, tous distincts, et qui se coupe librement (démontré, E012).
- Peirce demande qu'il y ait toujours de la place sur la ligne, et qu'on ne puisse pas la couper. Avec des points distincts, ces demandes se contredisent. Avec une identité graduée, elles s'accordent (démontré, E012).
- En 1892, Peirce dit que deux états se touchent immédiatement quand l'un est présent dans l'autre à un degré réduit. Des individus ainsi liés de proche en proche ne peuvent pas être coupés, si le temps est d'un seul tenant, et l'inverse est vrai aussi (démontré, [E010](enquetes/E010-mode-de-connexion.md)).
- Elle ne suppose pas que chaque point soit pleinement lui-même. En 1896, Peirce refuse cette pleine identité aux idées ([SWS 62](https://rayons.kenoseme.fr/lire/Peirce2020Charles?page=70&passage=The%20vagueness%20of%20every%20idea%20deprives%20it%20of%20absolute%20identity%20even%20with%20itself.)). Une fois qu'on y renonce, les résultats précédents sur la coupure et la perte des identités distinctes tiennent encore (démontré, [E009](enquetes/E009-individus-sans-identite.md)).
- En mars 1900, Peirce publie que les points d'une ligne ne deviennent distincts que lorsqu'on les détermine ([CP 3.568](https://rayons.kenoseme.fr/lire/Peirce1933Collected?page=384&passage=any%20possible%20multitude%20of%20points%2C%20once%20determined%2C%20become%20so%20distinct%20by%20the%20act%20of%20determination.)). Sur la ligne qu'on ne peut pas couper, les points marqués sont distincts, et les autres ne le sont pas tous (démontré, E012).
- En mai 1908, Peirce dit que sa théorie n'exige pas de la place pour une multitude infinie ([PMSW 222](https://rayons.kenoseme.fr/lire/Peirce2010Philosophy?page=267&passage=my%20own%20theory%20nowise%20necessitates%20there%20being%20more%2C%20or%20upon%20there%20necessarily%20being%20any%20at%20all%2C%20although%20it%20does%20suppose%20that%20there%20is%20room%20for%20a%20good%20many%20%28not%20necessarily%2C%20I%20think%2C%20even%20an%20infinite%20multitude%29.)).

**Ce qui n'est pas de Peirce.** Dans le manuscrit 28, il soutient presque l'inverse : la multitude, devenue assez grande, soude les individus ([NEM 3:98](https://rayons.kenoseme.fr/lire/Peirce1976NewIII?page=140&passage=a%20collection%20as%20large%20as%20that%20must%20by%20logical%20necessity%20exhibit%20the%20phenomenon%20of%20cementation%2C%20and%20hence%20the%20cementation%20is%20logically%20involved%20in%20the%20greatness%20of%20the%20collection.)). Et en 1900, c'est la place, non l'impossibilité de couper, qui fait la continuité ([CP 3.568](https://rayons.kenoseme.fr/lire/Peirce1933Collected?page=384&passage=there%20is%20room%20for%20any%20multitude%20at%20every%20part%20of%20the%20line%2C%20makes%20it%20continuous.%20Every%20point%20actually%20marked%20upon%20it%20breaks%20its%20continuity%2C%20in%20one%20sense.)). L'hypothèse porte sur la théorie de 1908, et c'est notre lecture.

**Ce qui la ferait tomber.**
- Un texte de 1908 ou d'après où la ligne serait faite de points distincts, ou pourrait être coupée.
- La preuve que la première règle de 1908 échoue sur la ligne qu'on ne peut pas couper (problème 3).
- Une autre explication de la perte d'identité, qui rendrait compte des mêmes textes sans parler de coupure.

## Les problèmes, par ordre de travail
L'ordre suit ce que Peirce appelle l'économie de la recherche : « cost; the value of the thing proposed, in itself; and its effect upon other projects » ([CP 7.220](https://rayons.kenoseme.fr/lire/Peirce1958Collected?page=161&passage=cost%3B%20the%20value%20of%20the%20thing%20proposed%2C%20in%20itself%3B%20and%20its%20effect%20upon%20other%20projects.)). Un coût est **faible** si les outils sont déjà dans le dépôt, **moyen** s'il faut une construction nouvelle ou des lectures, **élevé** s'il faut bâtir une théorie. On suit l'ordre du tableau. Les numéros ne changent pas, pour que les renvois restent justes.

| n° | Question | Axe | Coût |
|---|---|---|---|
| 1 | La qualité d'un tout se réduit-elle à celles de ses parties ? | Esthétique | faible |
| 14 | La ressemblance peut-elle tenir lieu d'identité ? | Identité, esthétique | moyen |
| 2 | Peut-on se passer d'instants ? | Vérité | moyen |
| 3 | La première règle vaut-elle sur la ligne qu'on ne peut pas couper ? | Parties | faible |
| 4 | Que dit « Multitude and Number », lu en entier ? | Multitudes | faible |
| 5 | En quoi l'analyse infinitésimale lisse diffère-t-elle du continu de Peirce ? | Modèles | moyen |
| 6 | Un point non marqué est-il général, ou vague ? | Identité | moyen |
| 7 | Le théorème 47 est-il vrai avec sa clause ? | Connexion | faible, puis élevé |
| 8 | Une même ligne peut-elle avoir l'égalité, la cohésion et la place ? | Modèles | élevé |
| 9 | Une seule ligne peut-elle avoir de la place pour toute multitude, sans pouvoir être coupée ? | Modèles | élevé |
| 10 | Que doit être une correspondance donnée par des règles ? | Identité | moyen |
| 11 | À quoi servent les trois valeurs de 1909 ? | Vérité | moyen |
| 12 | Que se passe-t-il si de nouveaux points apparaissent quand le savoir s'accroît ? | Possibilité | moyen |
| 13 | Les singularités et la cyclose des surfaces | Connexion | élevé |

« Esquisse » veut dire que l'idée de preuve paraît bonne, mais que rien n'est encore vérifié.

### 1. La qualité d'un tout se réduit-elle à celles de ses parties ?
- **Texte.** [EP 2:201](https://rayons.kenoseme.fr/lire/Peirce1998Essential?page=242&passage=must%20have%20a%20multitude%20of%20parts%20so%20related%20to%20one%20another%20as%20to%20impart%20a%20positive%20simple%20immediate%20quality%20to%20their%20totality) (1903) : un objet est esthétiquement bon s'il a « a multitude of parts so related to one another as to impart a positive simple immediate quality to their totality ». Les qualités esthétiques sont des qualités de totalités, que les parties ne peuvent porter en entier ([EP 2:201](https://rayons.kenoseme.fr/lire/Peirce1998Essential?page=242&passage=All%20there%20will%20be%20will%20be%20various%20esthetic%20qualities%2C%20that%20is%2C%20simple%20qualities%20of%20totalities%20not%20capable%20of)).
- **Définition.** Une qualité est **répandue** si elle vaut d'un tout exactement quand elle vaut de chacune des parties qui le composent. Peirce donne l'exemple de la couleur, qui n'existe qu'étendue sur une surface ([CP 6.126](https://rayons.kenoseme.fr/lire/Peirce1934Collected?page=583&passage=blue%2C%20it%20follows%20that%20the%20boundary%20is%20half%20red%20and%20half%20blue.%20In%20like%20manner%2C%20we%20find%20it%20necessary%20to)).
- **À démontrer.** (a) Une qualité répandue se ramène à une région : une partie la possède si et seulement si elle est contenue dans cette région. (b) « Être d'un seul tenant » et « revenir sur soi » ne sont pas répandues. (c) Deux touts peuvent avoir les mêmes petites parties et différer par une qualité du tout. L'anneau et la ligne donneraient l'exemple.
- **Ce qu'on apprendrait.** La phrase de Peirce aurait un sens précis : la qualité du tout vient de la façon dont les parties tiennent ensemble, et cela ne se voit dans aucune.
- **Réserve.** Une qualité de sentiment n'est pas une propriété topologique. On compare une structure, rien de plus.

### 14. La ressemblance peut-elle tenir lieu d'identité ?
- **Textes.** En 1896, les idées n'ont rien qui fasse d'elles celle-ci ou celle-là « independently of their likeness to one another » ([SWS 62](https://rayons.kenoseme.fr/lire/Peirce2020Charles?page=70&passage=Ideas%20have%20no%20hic%20et%20nunc%2C%20no%20hecceity%2C%20by%20which%20they%20could%20be%20this%20and%20that%20independently%20of%20their%20likeness%20to%20one%20another.)). En 1903, deux qualités sont « more or less unlike » ([PMSW 95](https://rayons.kenoseme.fr/lire/Peirce2010Philosophy?page=140&passage=Two%20qualities%20are%20more%20or%20less%20unlike.%20Identity%20belongs%20only%20to%20subjects%20of%20blind%20compulsion%20or%20force.%20There%20is%20no%20sense%20for%20example%20in%20asking%20how%20many%20shades%20of%20red%20there%20are)).
- **Le défaut à corriger.** Nos degrés disent *à quelles occasions* deux individus se confondent. Ils ne disent pas *combien* ils se ressemblent ([E009](enquetes/E009-individus-sans-identite.md), étape 10).
- **Une piste.** Donner à deux idées un écart, d'autant plus petit qu'elles se ressemblent, et permettre que l'écart d'une idée à elle-même ne soit pas nul. Les mathématiciens étudient de tels écarts sous le nom de *métriques partielles* (Matthews, 1994). L'identité graduée et la métrique partielle sont deux cas d'une même définition ([Bukatin et al.](https://www.cs.brandeis.edu/~bukatin/distances_and_equalities.html)).
- **Une contrainte.** En 1892, Peirce reproche à Cantor une définition qui repose sur des mesures, alors que la différence du continu et du discontinu n'en dépend pas ([CP 6.121](https://rayons.kenoseme.fr/lire/Peirce1934Collected?page=581&passage=it%20turns%20upon%20metrical%20considerations%3B%20while%20the%20distinction%20between%20a%20continuous%20and%20a%20discontinuous%20series%20is%20manifestly%20non-metrical.)). Un écart mesuré par des nombres tomberait sous ce reproche.
- **À démontrer.** (a) Si l'écart est un nombre, ne pas pouvoir couper devient trop facile : même la série des fractions ne se coupe plus. Esquisse : couper demanderait un écart infini entre les deux groupes. (b) Il existe une échelle de ressemblance sans nombres, où couper garde un sens.
- **Ce qu'on apprendrait.** Si la perte d'identité des possibles peut venir de leur ressemblance, et non seulement des occasions où ils se confondent. L'esthétique en dépend : elle compare des qualités sans en faire des individus.

### 2. Peut-on se passer d'instants ?
- **Textes.** [MS 144, dans Schmidt 2020, p. 68](https://rayons.kenoseme.fr/lire/Schmidt2020Peirce?page=8&passage=there%20is%20a%20petitio%20principii%20consisting%20in%20assuming%20that%20the%20%E2%80%9Cassignable%E2%80%9D%20instants%20are%20all%20the%20instants.) (vers 1900) : supposer que les instants assignables sont tous les instants, c'est une pétition de principe. [MS 144, dans Schmidt 2020, p. 69](https://rayons.kenoseme.fr/lire/Schmidt2020Peirce?page=9&passage=Since%20no%20instantaneous%20noon%20exists%20as%20a%20distinct%20part%20of%20time) : midi, comme instant, n'existe pas à titre de partie distincte. [MS 144, dans Schmidt 2020, p. 69](https://rayons.kenoseme.fr/lire/Schmidt2020Peirce?page=9&passage=Hence%2C%20the%20two%20lapses%20cannot%20form%20a%20lapse%2C%20unless%20the%20limiting%20instant%20is%20in%20both.) : deux durées n'en font une que si l'instant qui les limite est dans les deux.
- **Le défaut à corriger.** Nos degrés de vérité sont encore des parties de la ligne de l'analyse, qui est faite d'instants assignés ([E014](enquetes/E014-au-point-limite.md)).
- **À démontrer.** (a) Il existe des degrés de vérité d'un seul tenant, sans aucun instant, et une ligne qu'on ne peut pas couper, mesurée par eux. Esquisse : prendre les parties ouvertes d'un plan, et tenir pour négligeable tout groupe dénombrable de points. (b) Avec un temps à une dimension, c'est impossible : négliger un seul instant partage la durée en deux.
- **Ce qu'on apprendrait.** La règle du voisinage pourrait se dire sans instants, ce qui serait plus proche de Peirce que notre modèle actuel. Et l'on saurait pourquoi, dans le temps, l'instant doit rester comme limite sans être une partie.
- **Variante.** Un temps dont les parties formeraient la même algèbre que les parties de la ligne : la ligne mesurerait elle-même la vérité de ce qu'on dit d'elle. Esquisse : prendre pour temps les suites de nombres réels.

### 3. La première règle vaut-elle sur la ligne qu'on ne peut pas couper ?
- **Textes.** [CP 4.642](https://rayons.kenoseme.fr/lire/Peirce1933Collected?page=1005&passage=of%20a%20perfect%20continuum%20is%20the%20absolute%20generality%20with%20which%20two%20rules%20hold%20good%2C%20first%2C%20that%20every%20part%20has%20parts) (1908) : « every part has parts ». [CP 6.168](https://rayons.kenoseme.fr/lire/Peirce1934Collected?page=600&passage=contains%20no%20definite%20parts%3B%20that%20its%20parts%20are%20created%20in%20the%20act%20of%20defining%20them%20and%20the%20precise%20definition%20of%20them%20breaks%20the%20continuity.) (1903) : les parties sont créées par l'acte qui les définit.
- **À démontrer.** Appelons ouverte une partie qui contient, avec chacun de ses points, tout un segment autour de lui. Toute partie ouverte non vide en contient une autre, plus petite, et aucune ne se réduit à un point.
- **Si cela échoue,** les deux règles de 1908 n'ont pas de modèle commun dans notre cadre, et l'hypothèse directrice perd son principal intérêt.

### 4. « Multitude and Number », lu en entier
- **Texte.** CP 4.170-226 (1897). Nous n'en avons lu que le début et la fin.
- **À chercher.** Peirce y sépare-t-il ce qui vient du nombre et ce qui vient de la connexion ? [E003](enquetes/E003-ranger-les-multitudes.md), [E005](enquetes/E005-trichotomie-et-bon-ordre.md) et [E013](enquetes/E013-reunir-toutes-les-multitudes.md) en dépendent.

### 5. L'analyse infinitésimale lisse
- **Pourquoi elle.** Cette théorie admet des grandeurs de carré nul qui ne se réduisent pas à zéro, et sa ligne ne se coupe pas ([Bell 2008, fichier p. 44](https://rayons.kenoseme.fr/lire/Bell2008Primer?page=44&passage=in%20S%2C%20the%20smooth%20line%20is%20indecomposable%20in%20the%20sense%20that%20it%20cannot)). Schmidt la tient pour la candidate la plus prometteuse ([Schmidt 2020, p. 68](https://rayons.kenoseme.fr/lire/Schmidt2020Peirce?page=8&passage=This%20category-theoretic%20approach%20is%20perhaps%20the%20most%20promising%20contemporary%20candidate)).
- **Première différence.** Chez Peirce, en 1892, la somme de deux infinitésimaux est infinitésimale ([CP 6.111](https://rayons.kenoseme.fr/lire/Peirce1934Collected?page=574&passage=for%20the%20sum%20of%20the%20two%20infinitesimal%20intervals%20is%20itself%20infinitesimal%2C%20so%20that%20it%20is%20immediately%20perceived.)). Dans cette théorie, le voisinage infinitésimal ne se transmet pas de proche en proche ([Bell 2008, fichier p. 37](https://rayons.kenoseme.fr/lire/Bell2008Primer?page=37&passage=Show%20that%20the%20neighbour%20relation%20is%20reflexive%20and%20symmetric%2C%20but%20not%20transitive.)).
- **À faire.** Comparer sa ligne et la nôtre sur quatre points : la coupure, l'identité des points, la place, l'effet d'une marque. Dire quels textes de Peirce chacune respecte.

### 6. Un point non marqué est-il général, ou vague ?
- **Textes.** De 1897 à 1903, le tiers exclu ne vaut pas pour un possible, qui est donc général ([CP 4.172](https://rayons.kenoseme.fr/lire/Peirce1933Collected?page=611&passage=and%20continuity%20and%20generality%20are%20two%20names%20for%20the%20same%20absence%20of%20distinction%20of%20individuals.%20When%20the%20universe%20of%20discourse), [CP 6.168](https://rayons.kenoseme.fr/lire/Peirce1934Collected?page=599&passage=we%20must%20either%20say%20that%20a%20continuous%20line%20contains%20no%20points%20or%20we%20must%20say%20that%20the%20principle%20of%20excluded%20middle%20does%20not%20hold%20of%20these%20points.)). À partir de 1905, c'est le principe de contradiction qui ne vaut pas pour lui, et il est donc vague ([LF 1:160](https://rayons.kenoseme.fr/lire/Peirce2020Logic?page=180&passage=possibility%20is%20its%20emancipation%20from%20the%20Principle%20of%20Contradiction%2C%20while%20it%20remains%20subject%20to%20the%20Principle%20of%20Excluded%20Third%3B%20while), [PMSW 215](https://rayons.kenoseme.fr/lire/Peirce2010Philosophy?page=260&passage=the%20unoccupied%20points%20of%20a%20line%20are%20mere%20possibilities%20of%20points%2C%20and%20as%20such%20are%20not%20subject%20to%20the%20law%20of%20contradiction%2C%20for%20what%20merely%20can%20be%20may%20also%20not%20be.)).
- **Ce qu'on a.** Un même point peut être général sous un rapport et vague sous un autre ([E008](enquetes/E008-possible-et-non-construit.md)). C'est notre reconstruction, non un texte de Peirce.
- **À faire.** Relire les textes de 1905 à 1909, et dire si un seul modèle peut servir aux deux périodes.

### 7. Le théorème 47, avec sa clause
- **Texte.** [NEM 2:184](https://rayons.kenoseme.fr/lire/Peirce1976NewII?page=218&passage=Every%20continuum%20without%20singularities%20returns%20into%20itself.) (vers 1895) : « Every continuum without singularities returns into itself. »
- **À démontrer.** (a) Une ligne ordonnée qui contient ses limites a deux bouts, donc deux singularités. (b) Un continu à une dimension, qui contient ses limites et n'a pas de singularité, revient sur lui-même. Le premier point est facile. Le second demande de classer tous les continus à une dimension.

### 8. L'égalité, la cohésion et la place, sur une même ligne
- **Ce qu'on a.** Deux lignes qu'on ne peut pas couper. L'une a autant de points que de sous-collections possibles de points (E013). L'autre a de la place entre deux groupes dénombrables de points (E012). Aucune n'a les deux.
- **À démontrer.** Une ligne a les trois traits. La place oblige à avoir beaucoup plus de points que la première ligne : au moins autant que de sous-collections de nombres réels. Esquisse : décrire chaque point, autour de chaque occasion, par l'un des points d'une liste aussi longue que les nombres réels.
- **Ce qu'on apprendrait.** La définition du manuscrit 28 et la demande de place seraient compatibles sur une seule ligne. Sinon, Peirce aurait dû choisir.

### 9. Une seule ligne, de la place pour toute multitude
- **Ce qu'on a.** Avec des points distincts, une seule ligne a toujours de la place, à une similitude près ([E011](enquetes/E011-toujours-de-la-place.md)). La ligne qu'on ne peut pas couper n'en a qu'en puissance : il faut l'agrandir pour chaque multitude.
- **À chercher.** Existe-t-il une ligne qui réunisse tous ces agrandissements, sans qu'on puisse la couper ? Est-elle unique ?

### 10. Des correspondances données par des règles
- **Texte.** [CP 4.178](https://rayons.kenoseme.fr/lire/Peirce1933Collected?page=614&passage=it%20must%20not%20be%20supposed%20that%20even%20if%20a%20collection%20is%20so%20great%20that%20the%20constituent%20units%20lose%20their%20individual%20identity%2C%20a%20one-to-one%20relation%20necessarily%20becomes%20impossible.) (1897) : des unités sans identité individuelle peuvent encore être mises en correspondance, par des règles générales ([CP 4.178](https://rayons.kenoseme.fr/lire/Peirce1933Collected?page=614&passage=the%20general%20rules%20of%20the%20genesis%20of%20the%20two%20collections%20necessitate%20the%20falling%20of%20all%20the%20other%20individuals%20into%20their%20places%20in%20the%20correspondence)).
- **La difficulté.** Si la correspondance respecte elle-même l'identité, aucune collection n'égale ses sous-collections (démontré, E013). Peirce semble pourtant demander les deux.
- **Un indice contraire.** En 1900, il dit qu'être apparié un à un à des individus distincts suffit à rendre distinct ([CP 3.568](https://rayons.kenoseme.fr/lire/Peirce1933Collected?page=383&passage=For%20individuals%20can%20only%20be%20distinct%20from%20one%20another%20in%20three%20ways)). C'est ce qu'on attend de correspondances qui respectent l'identité.
- **À chercher.** Un sens du mot « règle » qui lève la difficulté, ou la preuve qu'il n'y en a pas.

### 11. Les trois valeurs de 1909
- **Ce qu'on a.** Les tables de Peirce ne rendent pas la règle du voisinage pour « et » ni pour « non » (démontré, E014).
- **À chercher.** À quoi elles servent alors. Il faut d'abord lire l'article de Lane de 1999, qui n'est pas encore dans la bibliothèque de travail.

### 12. De nouveaux points, d'un état du savoir à l'autre
- **Ce qu'on a.** Si tous les points sont donnés dans un état premier du savoir, la ligne se coupe (démontré, E008).
- **Texte.** En 1900, il n'y a sur la ligne que les points déterminés, « but ever a greater collection remains determinable » ([CP 3.568](https://rayons.kenoseme.fr/lire/Peirce1933Collected?page=383&passage=Those%20do%20form%20a%20collection%3B%20but%20ever%20a%20greater%20collection%20remains%20determinable%20upon%20the%20line.)).
- **À chercher.** Ce que cela devient si des points nouveaux apparaissent en cours de route. C'est ce qui permettrait de comparer sérieusement Peirce et Brouwer.

### 13. Les surfaces
- **Textes.** [CP 4.225](https://rayons.kenoseme.fr/lire/Peirce1933Collected?page=652&passage=The%20cyclosis%20of%20a%20spherical%20surface%20is%200%3B%20that%20of%20an%20unlimited%20plane%20is%201) (1897), sur la cyclose. [NEM 3:470](https://rayons.kenoseme.fr/lire/Peirce1976NewIII?page=514&passage=isolated%20places%20from%20every%20part%20of%20which%20the%20possibilities%20of%20motion%20are%20different%20from%20those%20of%20motion%20from%20ordinary%20places%20of%20the%20same%20dimensionality), sur les places singulières.
- **Ce qu'on a.** Le compte des singularités d'une ligne est vérifié ([E010](enquetes/E010-mode-de-connexion.md)). La table de la cyclose paraît juste, mais elle n'est pas vérifiée dans Lean.

### Suspendu
À la limite, Peirce laisse deux réponses ouvertes vers 1900 : l'énoncé n'y est ni vrai ni non vrai, ou il y est les deux ([MS 144, dans Schmidt 2020, p. 69](https://rayons.kenoseme.fr/lire/Schmidt2020Peirce?page=9&passage=If%20a%20proposition%20is%20true%20up%20to%20an%20instant%20and%20from%20that%20instant%20ceases%20to%20be%20true%2C%20it%20is%20at%20that%20instant%20either%20both%20true%20and%20not%20true%2C%20or%20neither%20true%20nor%20not%20true.)). En 1896, il disait qu'un point peut appartenir « indifferently » à trois parties de couleurs différentes ([CP 2.339](https://rayons.kenoseme.fr/lire/Peirce1931CollectedVolumes?page=622&passage=Even%20a%20point%20of%20that%20surface%20may%20belong%20indifferently%20to%20three%20or%20more%20differently%20colored%20parts.)). Nous n'avons traité que la première réponse. La seconde demande une autre logique, faite sur des parties qui contiennent leur bord. Ce travail est suspendu.

## Ce qui manque du côté des textes
- Le manuscrit 144 ne nous est connu que par la transcription de Schmidt (2020). Il faudrait voir le manuscrit.
- Le 24 mai 1908, Peirce annonce deux définitions du continu parfait et n'en donne qu'une ([PMSW 221](https://rayons.kenoseme.fr/lire/Peirce2010Philosophy?page=266&passage=Peirce%20promises%20two%20definitions%20each%20of%20%E2%80%98imperfect%20continuum%E2%80%99%20and%20%E2%80%98perfect%20continuum%E2%80%99%20but%20only%20delivers%20one%20definition%20of%20the%20latter.)).
- Les livres et articles à obtenir sont dans la [bibliographie](BIBLIOGRAPHIE.md).

## Comment une question avance
1. On lit les textes, puis ce qu'en disent les spécialistes.
2. On traduit, en disant ce que la traduction perd.
3. On essaie dans Lean : une preuve, un contre-exemple, ou un modèle.
4. On écrit l'enquête, avec ce qui la ferait réviser.
5. On met la carte à jour. Si le résultat touche l'hypothèse directrice, on le dit ici.

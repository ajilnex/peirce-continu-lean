import PeirceLean.Cadres.LoiGenerale

/-!
  Ce qu'une règle générale exige d'une relation entre individus possibles. Enquête E018.

  Peirce, 1898 (RLT 248-250), cherche la loi d'un système d'individus seulement possibles. Il part
  d'une relation r à deux places. Si A est r de B et B de C, faut-il que A soit r de C, ou C de A ?
  L'un ou l'autre conviendrait, « only there must be a general rule about it ». La règle « C est r
  de A » se contredit dès qu'on prend un quatrième individu. L'autre règle range les individus en
  ligne, mais elle rend possibles deux individus d'exception, un premier et un dernier : « The
  generality of the case is destroyed by those two points of discontinuity ». Aucun continu parfait
  ne se définit donc par une relation à deux places. Avec une relation à trois places, on obtient
  une ligne qui revient sur elle-même, sans exception.

  Trois mots servent ici, chacun pris dans un texte.
  - *Inépuisable* : quelle que soit une multitude, la loi admet autant de marques. « No possible
    multitude of singulars is adequate to it » (CP 5.530). C'est ce que Peirce appelle la généralité
    de la ligne.
  - *Régulière* : la loi dit la même chose de deux groupes d'autant de marques. On peut porter l'un
    sur l'autre sans changer aucune relation. Peirce appelle régularité le fait que la même chose
    soit vraie de chaque portion (CP 7.535). Il parle de portions, et nous de groupes de marques.
  - *Parfaite* : de plus, aucune marque n'est d'exception dans son groupe. On peut porter chacune à
    la place de chaque autre (RLT 250).

  Ce que ce fichier démontre :
  - une loi régulière ne se coupe pas tant que rien n'est marqué, et aucune place ne s'y ferme ;
  - une relation quelconque « x est lié à y » a les trois traits retenus par l'enquête E017 : on ne
    la coupe pas tant que rien n'est marqué, une marque y sépare des points, et aucune place ne s'y
    ferme jamais. Elle n'est pourtant pas régulière : une paire liée diffère d'une paire non liée.
    L'arbre, où deux branches ne se comparent pas, ne l'est pas non plus, ni la série où des membres
    se suivent immédiatement ;
  - l'argument de Peirce est juste. Sa première règle est sans défaut pour trois individus, et un
    quatrième l'interdit. Une loi régulière, faite d'une relation à deux places qui ne vaut que dans
    un sens, range en ligne tout groupe d'au moins quatre marques ;
  - aucune loi parfaite ne se fait avec une seule relation à deux places, sinon celle où la relation
    vaut de toutes les paires ou d'aucune ;
  - la loi de la ligne est inépuisable et régulière, et n'est pas parfaite. Celle de l'anneau est
    inépuisable et parfaite. Celle d'une simple collection l'est aussi, mais elle ne dit rien ;
  - une exception peut tenir à la collection et non à la loi. Parmi 0, 1, 2, …, le premier est
    d'exception, et il cesse de l'être si l'on prolonge la suite en arrière. Peirce l'a dit vers
    1895 (NEM 3:43). La loi de la ligne, elle, permet toujours un groupe qui a un premier.
-/

namespace LoiGenerale

variable {K : Type} {a : K → Type}

/-! ### Une loi inépuisable, régulière, parfaite -/

/-- Les relations d'un stade, vues d'une partie de ses marques. -/
def restreintes {P S : Type} (r : Relations a S) (f : P → S) : Relations a P :=
  fun k v => r k (f ∘ v)

/-- Cette partie passe dans le stade entier. -/
def Passage.partie {P S : Type} (r : Relations a S) {f : P → S} (hf : Function.Injective f) :
    Passage (restreintes r f) r where
  vers := f
  distinct := hf
  garde := fun _ _ => Iff.rfl

/-- La loi est inépuisable : quelle que soit la multitude S, elle admet autant de marques. -/
def Inepuisable (L : Loi a) : Prop := ∀ S : Type, ∃ r : Relations a S, L.admet S r

/-- La loi est régulière : elle dit la même chose de deux groupes d'autant de marques. On peut
porter l'un sur l'autre sans changer aucune relation. -/
def Reguliere (L : Loi a) : Prop :=
  ∀ (S T : Type) (r : Relations a S) (r' : Relations a T), L.admet S r → L.admet T r' →
    Finite S → Nonempty (S ≃ T) → Nonempty (Passage r r')

/-- La loi est parfaite : de plus, aucune marque n'est d'exception dans son groupe. On peut porter
chacune à la place de chaque autre sans changer aucune relation. -/
def Parfaite (L : Loi a) : Prop :=
  Reguliere L ∧ ∀ (S : Type) (r : Relations a S), L.admet S r → Finite S →
    ∀ x y : S, ∃ f : Passage r r, f.vers x = y

/-- Une loi régulière ne se coupe pas tant que rien n'est marqué. Deux points, pris chacun à part,
sont deux groupes d'une seule marque, et la loi en dit la même chose. -/
theorem reguliere_indivisible {L : Loi a} (hL : Reguliere L) {M : Type} [IsEmpty M]
    (rM : Relations a M) : Indivisible L rM := by
  refine (indivisible_ssi_semblables L rM).mpr fun S T r r' hS hT _ _ x y k => ?_
  have seul : ∀ (U : Type) (z : U), Function.Injective fun _ : Unit => z := fun _ _ _ _ _ => rfl
  obtain ⟨f⟩ := hL Unit Unit (restreintes r fun _ => x) (restreintes r' fun _ => y)
    (L.parties (Passage.partie r (seul S x)) hS) (L.parties (Passage.partie r' (seul T y)) hT)
    inferInstance ⟨Equiv.refl _⟩
  exact f.garde k fun _ => ()

/-- Dans une loi régulière, aucune place ne se ferme. Soit un groupe d'une marque de plus que S, et t
l'une de ses marques : on peut compléter S par une seule marque, qui aura les relations de t. -/
theorem toute_place {L : Loi a} (hL : Reguliere L) {S T : Type} [Finite S] {r : Relations a S}
    {r' : Relations a T} (hS : L.admet S r) (hT : L.admet T r') (t : T)
    (e : S ≃ {x : T // x ≠ t}) :
    ∃ f : Passage r r', ∀ y, (∃ x, f.vers x = y) ↔ y ≠ t := by
  obtain ⟨f⟩ := hL S {x : T // x ≠ t} r (restreintes r' Subtype.val) hS
    (L.parties (Passage.partie r' Subtype.val_injective) hT) inferInstance ⟨e⟩
  refine ⟨f.puis (Passage.partie r' Subtype.val_injective), fun y => ⟨?_, fun hy => ?_⟩⟩
  · rintro ⟨x, rfl⟩
    exact (f.vers x).2
  · obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective_of_equiv e).mp f.distinct ⟨y, hy⟩
    exact ⟨x, congrArg Subtype.val hx⟩

theorem paire_de {S : Type} (v : Bool → S) : v = paire (v false) (v true) := by
  funext b
  cases b <;> rfl

theorem paire_distincte {S : Type} {x y : S} (h : x ≠ y) : Function.Injective (paire x y) := by
  intro b b' e
  cases b <;> cases b'
  · rfl
  · exact absurd e h
  · exact absurd (Eq.symm e) h
  · rfl

theorem triple_distinct {S : Type} {x y z : S} (h1 : x ≠ y) (h2 : y ≠ z) (h3 : z ≠ x) :
    Function.Injective (triple x y z) := by
  intro p q e
  cases p <;> cases q
  · rfl
  · exact absurd e h1
  · exact absurd (Eq.symm e) h3
  · exact absurd (Eq.symm e) h1
  · rfl
  · exact absurd e h2
  · exact absurd e h3
  · exact absurd (Eq.symm e) h2
  · rfl

instance : Finite Place3 := by
  refine Finite.of_injective
    (fun p : Place3 => (match p with | .un => 0 | .deux => 1 | .trois => 2 : Fin 3)) ?_
  intro p q h
  cases p <;> cases q <;> first | rfl | exact absurd h (by decide)

/-! ### Une relation quelconque a les trois traits de l'enquête E017 -/

/-- La loi d'une relation quelconque et réciproque, « x est lié à y ». -/
def graphe : Loi (fun _ : Unit => Bool) where
  admet := fun S r => (∀ x : S, ¬ r () (paire x x)) ∧
    ∀ x y : S, r () (paire x y) → r () (paire y x)
  parties := by
    intro S T r r' f h
    have e : ∀ x y, r () (paire x y) ↔ r' () (paire (f.vers x) (f.vers y)) := by
      intro x y
      rw [← paire_vers]
      exact f.garde () (paire x y)
    exact ⟨fun x hx => h.1 _ ((e x x).mp hx),
      fun x y h1 => (e y x).mpr (h.2 _ _ ((e x y).mp h1))⟩

/-- Premier trait : on ne la coupe pas tant que rien n'est marqué. -/
theorem graphe_indivisible {M : Type} [IsEmpty M] (rM : Relations (fun _ : Unit => Bool) M) :
    Indivisible graphe rM := by
  refine (indivisible_ssi_semblables graphe rM).mpr fun S T r r' hS hT _ _ x y k => ?_
  rw [paire_soi, paire_soi]
  exact ⟨fun h => absurd h (hS.1 x), fun h => absurd h (hT.1 y)⟩

/-- Deuxième trait : une marque sépare un point qui lui est lié d'un point qui ne l'est pas. -/
theorem graphe_coupe {M S : Type} {rM : Relations (fun _ : Unit => Bool) M}
    {r : Relations (fun _ : Unit => Bool) S} (hS : graphe.admet S r) (i : Passage rM r) {x y : S}
    {m : M} (hx : r () (paire x (i.vers m))) (hy : ¬ r () (paire y (i.vers m))) :
    ∃ c : Coupe graphe rM, c.P.vaut S r i x ∧ c.Q.vaut S r i y := by
  refine (trois_facons graphe hS i x y).mpr ⟨fun e => hy (e ▸ hx), Or.inr (Or.inr
    ⟨(), paire none (some m), ⟨true, m, rfl⟩, fun h => hy ?_⟩)⟩
  have ex : avec i x ∘ paire none (some m) = paire x (i.vers m) := paire_vers _ _ _
  have ey : avec i y ∘ paire none (some m) = paire y (i.vers m) := paire_vers _ _ _
  rw [ex, ey] at h
  exact h.mp hx

/-- Troisième trait : aucune place ne se ferme. À tout stade, et pour n'importe quelle partie A des
marques, on peut encore marquer un point lié à celles de A et à elles seules. -/
theorem graphe_ouvert {S : Type} {r : Relations (fun _ : Unit => Bool) S} (hS : graphe.admet S r)
    (A : S → Prop) :
    ∃ (r' : Relations (fun _ : Unit => Bool) (Option S)) (f : Passage r r'),
      graphe.admet (Option S) r' ∧ (∀ x, f.vers x ≠ none) ∧
        ∀ x, r' () (paire none (f.vers x)) ↔ A x := by
  let l : Option S → Option S → Prop := fun o o' =>
    match o, o' with
    | some x, some y => r () (paire x y)
    | some x, none => A x
    | none, some y => A y
    | none, none => False
  refine ⟨fun _ v => l (v false) (v true), ⟨some, Option.some_injective S, fun _ v => ?_⟩,
    ⟨?_, ?_⟩, Option.some_ne_none, fun x => Iff.rfl⟩
  · have e := paire_de v
    constructor
    · intro h
      rw [e] at h
      exact h
    · intro h
      rw [e]
      exact h
  · intro o
    cases o with
    | none => exact fun h => h
    | some x => exact hS.1 x
  · intro o o' h
    cases o with
    | none =>
      cases o' with
      | none => exact h
      | some y => exact h
    | some x =>
      cases o' with
      | none => exact h
      | some y => exact hS.2 x y h

/-- Et pourtant elle n'est pas régulière : une paire liée diffère d'une paire non
liée. -/
theorem graphe_irregulier : ¬ Reguliere graphe := by
  intro h
  let r : Relations (fun _ : Unit => Bool) Bool := fun _ v => v false ≠ v true
  let r' : Relations (fun _ : Unit => Bool) Bool := fun _ _ => False
  obtain ⟨f⟩ := h Bool Bool r r' ⟨fun x hx => hx rfl, fun x y hx hy => hx (Eq.symm hy)⟩
    ⟨fun _ h => h, fun _ _ h => h⟩ inferInstance ⟨Equiv.refl _⟩
  exact (f.garde () (paire false true)).mp Bool.false_ne_true

/-- La loi de l'arbre : « avant » range tous ceux qui viennent avant un même point, et rien de
plus. Deux branches ne se comparent pas. -/
def arbre : Loi (fun _ : Unit => Bool) where
  admet := fun S r => (∀ x : S, ¬ r () (paire x x)) ∧
    (∀ x y z : S, r () (paire x y) → r () (paire y z) → r () (paire x z)) ∧
    ∀ x y z : S, r () (paire x z) → r () (paire y z) →
      r () (paire x y) ∨ x = y ∨ r () (paire y x)
  parties := by
    intro S T r r' f h
    have e : ∀ x y, r () (paire x y) ↔ r' () (paire (f.vers x) (f.vers y)) := by
      intro x y
      rw [← paire_vers]
      exact f.garde () (paire x y)
    refine ⟨fun x hx => h.1 _ ((e x x).mp hx), fun x y z h1 h2 =>
      (e x z).mpr (h.2.1 _ _ _ ((e x y).mp h1) ((e y z).mp h2)), fun x y z h1 h2 => ?_⟩
    rcases h.2.2 _ _ _ ((e x z).mp h1) ((e y z).mp h2) with h3 | h3 | h3
    · exact Or.inl ((e x y).mpr h3)
    · exact Or.inr (Or.inl (f.distinct h3))
    · exact Or.inr (Or.inr ((e y x).mpr h3))

/-- Deux points d'un même chemin, deux points de deux branches : la loi de l'arbre fait une
différence entre des paires. Elle n'est pas régulière. -/
theorem arbre_irregulier : ¬ Reguliere arbre := by
  intro h
  let r : Relations (fun _ : Unit => Bool) Bool := fun _ v => v false = false ∧ v true = true
  let r' : Relations (fun _ : Unit => Bool) Bool := fun _ _ => False
  have hr : arbre.admet Bool r := by
    refine ⟨fun x hx => ?_, fun x y z h1 h2 => ⟨h1.1, h2.2⟩, fun x y z h1 h2 => ?_⟩
    · exact Bool.false_ne_true (Eq.trans (Eq.symm hx.1) hx.2)
    · exact Or.inr (Or.inl (Eq.trans h1.1 (Eq.symm h2.1)))
  obtain ⟨f⟩ := h Bool Bool r r' hr ⟨fun _ h => h, fun _ _ _ h _ => h, fun _ _ _ h _ => h.elim⟩
    inferInstance ⟨Equiv.refl _⟩
  exact (f.garde () (paire false true)).mp ⟨rfl, rfl⟩

/-! ### L'argument de Peirce : la règle générale d'une relation à deux places -/

/-- La première règle essayée par Peirce, pour une relation à deux places qui ne vaut que dans un
sens : si A est r de B et B de C, alors C est r de A. -/
def PremiereRegle {S : Type} (r : S → S → Prop) : Prop :=
  (∀ x y, r x y → ¬ r y x) ∧ (∀ x y, x ≠ y → r x y ∨ r y x) ∧ ∀ x y z, r x y → r y z → r z x

/-- Trois individus peuvent la suivre : chacun est r du suivant, et le dernier l'est du premier. -/
theorem premiere_regle_a_trois : PremiereRegle fun x y : Fin 3 => y = x + 1 := by
  unfold PremiereRegle
  decide

/-- Un quatrième l'interdit. C'est la table de Peirce, RLT 249. -/
theorem premiere_regle_pas_quatre {S : Type} {r : S → S → Prop} (h : PremiereRegle r)
    {A B C D : S} (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D) (hBC : B ≠ C) (hBD : B ≠ D)
    (hCD : C ≠ D) : False := by
  obtain ⟨sens, deux, tour⟩ := h
  -- dès que x est r de y, y est r de tout troisième individu
  have suite : ∀ x y z, r x y → x ≠ z → y ≠ z → r y z := by
    intro x y z hxy hxz hyz
    rcases deux y z hyz with h1 | h1
    · exact h1
    · rcases deux x z hxz with h2 | h2
      · exact absurd (tour x z y h2 h1) (sens x y hxy)
      · exact tour z x y h2 hxy
  have fin : ∀ x y, r x y → x ≠ C → y ≠ C → x ≠ D → y ≠ D → False := by
    intro x y hxy h1 h2 h3 h4
    have hC := suite x y C hxy h1 h2
    have hD := suite x y D hxy h3 h4
    rcases deux C D hCD with h | h
    · exact sens y D hD (tour y C D hC h)
    · exact sens y C hC (tour y D C hD h)
  rcases deux A B hAB with h | h
  · exact fin A B h hAC hBC hAD hBD
  · exact fin B A h hBC hAC hBD hAD

/-- Si la loi est régulière, deux groupes de même taille se correspondent marque à
marque. -/
theorem correspondance {L : Loi (fun _ : Unit => Bool)} (hL : Reguliere L)
    {P S T : Type} [Finite P] {r : Relations (fun _ : Unit => Bool) S}
    {r' : Relations (fun _ : Unit => Bool) T} (hS : L.admet S r) (hT : L.admet T r')
    {g : P → S} {g' : P → T} (hg : Function.Injective g) (hg' : Function.Injective g') :
    ∃ σ : P → P, Function.Injective σ ∧
      ∀ p q, r () (paire (g p) (g q)) ↔ r' () (paire (g' (σ p)) (g' (σ q))) := by
  obtain ⟨f⟩ := hL P P (restreintes r g) (restreintes r' g')
    (L.parties (Passage.partie r hg) hS) (L.parties (Passage.partie r' hg') hT)
    inferInstance ⟨Equiv.refl P⟩
  refine ⟨f.vers, f.distinct, fun p q => ?_⟩
  have h : r () (g ∘ paire p q) ↔ r' () (g' ∘ (f.vers ∘ paire p q)) := f.garde () (paire p q)
  have e1 : g ∘ paire p q = paire (g p) (g q) := paire_vers g p q
  have e2 : g' ∘ (f.vers ∘ paire p q) = paire (g' (f.vers p)) (g' (f.vers q)) := by
    rw [paire_vers, paire_vers]
  rwa [e1, e2] at h

/-- Peirce, RLT 248-249. Soit une loi régulière, faite d'une seule relation à deux
places, où aucune marque n'est en relation avec elle-même. S'il y a une paire où la relation ne vaut
que dans un sens, et au moins quatre marques, la relation les range toutes en ligne. -/
theorem ordre_de_peirce {L : Loi (fun _ : Unit => Bool)} (hL : Reguliere L) {S : Type}
    {r : Relations (fun _ : Unit => Bool) S} (hS : L.admet S r) (h0 : ∀ x, ¬ r () (paire x x))
    (h1 : ∃ x y, r () (paire x y) ∧ ¬ r () (paire y x))
    (h4 : ∃ q : Fin 4 → S, Function.Injective q) : ligne.admet S r := by
  obtain ⟨x0, y0, hxy, hyx⟩ := h1
  have hne : x0 ≠ y0 := fun e => hyx (by rw [e] at hxy ⊢; exact hxy)
  -- toute paire a un sens et un seul
  have sens : ∀ x y, x ≠ y → (r () (paire x y) ∧ ¬ r () (paire y x)) ∨
      (r () (paire y x) ∧ ¬ r () (paire x y)) := by
    intro x y h
    obtain ⟨σ, hσ, hr⟩ := correspondance hL hS hS (paire_distincte h) (paire_distincte hne)
    have k1 := hr false true
    have k2 := hr true false
    have hd : σ false ≠ σ true := fun e => Bool.false_ne_true (hσ e)
    cases hf : σ false <;> cases ht : σ true
    · exact absurd (hf.trans ht.symm) hd
    · rw [hf, ht] at k1 k2
      exact Or.inl ⟨k1.mpr hxy, fun h' => hyx (k2.mp h')⟩
    · rw [hf, ht] at k1 k2
      exact Or.inr ⟨k2.mpr hxy, fun h' => hyx (k1.mp h')⟩
    · exact absurd (hf.trans ht.symm) hd
  have deux : ∀ x y, x ≠ y → r () (paire x y) ∨ r () (paire y x) := fun x y h =>
    (sens x y h).imp And.left And.left
  have un : ∀ x y, r () (paire x y) → ¬ r () (paire y x) := by
    intro x y h h'
    have hd : x ≠ y := fun e => h0 y (by rw [e] at h; exact h)
    rcases sens x y hd with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact h2 h'
    · exact h2 h
  -- si un groupe de trois a une marque en relation avec les deux autres, tous en ont une
  have tete : ∀ g g' : Place3 → S, Function.Injective g → Function.Injective g' →
      (∃ p, ∀ q, q ≠ p → r () (paire (g' p) (g' q))) →
        ∃ p, ∀ q, q ≠ p → r () (paire (g p) (g q)) := by
    rintro g g' hg hg' ⟨p', hp'⟩
    obtain ⟨σ, hσ, hr⟩ := correspondance hL hS hS hg hg'
    obtain ⟨p, hp⟩ := (Finite.injective_iff_surjective.mp hσ) p'
    refine ⟨p, fun q hq => (hr p q).mpr ?_⟩
    rw [hp]
    exact hp' (σ q) fun e => hq (hσ (e.trans hp.symm))
  -- parmi quatre marques, un groupe de trois en a une
  have existe : ∃ g' : Place3 → S, Function.Injective g' ∧
      ∃ p, ∀ q, q ≠ p → r () (paire (g' p) (g' q)) := by
    by_contra hno
    have n : ∀ x y z : S, x ≠ y → y ≠ z → z ≠ x → r () (paire x y) → r () (paire x z) → False := by
      intro x y z hxy' hyz hzx h2 h3
      refine hno ⟨triple x y z, triple_distinct hxy' hyz hzx, Place3.un, fun q hq => ?_⟩
      cases q with
      | un => exact absurd rfl hq
      | deux => exact h2
      | trois => exact h3
    obtain ⟨q, hq⟩ := h4
    have d : ∀ i j : Fin 4, i ≠ j → q i ≠ q j := fun i j hij e => hij (hq e)
    have d01 := d 0 1 (by decide)
    have d02 := d 0 2 (by decide)
    have d03 := d 0 3 (by decide)
    have d12 := d 1 2 (by decide)
    have d13 := d 1 3 (by decide)
    have d23 := d 2 3 (by decide)
    rcases deux _ _ d01 with h | h
    · have h2 := (deux _ _ d02).resolve_left fun h' => n _ _ _ d01 d12 d02.symm h h'
      have h3 := (deux _ _ d03).resolve_left fun h' => n _ _ _ d01 d13 d03.symm h h'
      rcases deux _ _ d23 with h' | h'
      · exact n _ _ _ d02.symm d03 d23.symm h2 h'
      · exact n _ _ _ d03.symm d02 d23 h3 h'
    · have h2 := (deux _ _ d12).resolve_left fun h' => n _ _ _ d01.symm d02 d12.symm h h'
      have h3 := (deux _ _ d13).resolve_left fun h' => n _ _ _ d01.symm d03 d13.symm h h'
      rcases deux _ _ d23 with h' | h'
      · exact n _ _ _ d12.symm d13 d23.symm h2 h'
      · exact n _ _ _ d13.symm d12 d23 h3 h'
  obtain ⟨g', hg', hp'⟩ := existe
  refine ⟨h0, fun x y z h2 h3 => ?_, fun x y => ?_⟩
  · have hxy' : x ≠ y := fun e => h0 y (by rw [e] at h2; exact h2)
    have hyz : y ≠ z := fun e => h0 z (by rw [e] at h3; exact h3)
    have hzx : z ≠ x := fun e => un x y h2 (by rw [e] at h3; exact h3)
    obtain ⟨p, hp⟩ := tete _ g' (triple_distinct hxy' hyz hzx) hg' hp'
    cases p with
    | un => exact hp Place3.trois (by intro e; cases e)
    | deux => exact absurd (hp Place3.un (by intro e; cases e)) (un x y h2)
    | trois => exact absurd (hp Place3.deux (by intro e; cases e)) (un y z h3)
  · by_cases e : x = y
    · exact Or.inr (Or.inl e)
    · exact (deux x y e).imp id Or.inr

/-- Peirce, RLT 250 : « no perfect continuum can be defined by a dyadic relation ». Si une loi
parfaite n'a qu'une relation, à deux places, cette relation ne distingue rien : elle vaut de toutes
les paires de marques différentes, ou d'aucune. -/
theorem pas_de_continu_parfait_dyadique {L : Loi (fun _ : Unit => Bool)} (hL : Parfaite L)
    {S : Type} {r : Relations (fun _ : Unit => Bool) S} (hS : L.admet S r) {x y x' y' : S}
    (h : x ≠ y) (h' : x' ≠ y') : r () (paire x y) ↔ r () (paire x' y') := by
  have retour : ∀ u v : S, u ≠ v → (r () (paire u v) ↔ r () (paire v u)) := by
    intro u v huv
    obtain ⟨f, hf⟩ := hL.2 Bool (restreintes r (paire u v))
      (L.parties (Passage.partie r (paire_distincte huv)) hS) inferInstance false true
    have ht : f.vers true = false := by
      cases e : f.vers true
      · rfl
      · exact absurd (f.distinct (hf.trans e.symm)) Bool.false_ne_true
    have g : r () (paire u v ∘ paire false true) ↔
        r () (paire u v ∘ (f.vers ∘ paire false true)) := f.garde () (paire false true)
    have e1 : paire u v ∘ paire false true = paire u v := paire_vers (paire u v) false true
    have e2 : paire u v ∘ (f.vers ∘ paire false true) = paire v u := by
      rw [paire_vers, paire_vers, hf, ht]
      rfl
    rwa [e1, e2] at g
  obtain ⟨σ, hσ, hr⟩ := correspondance hL.1 hS hS (paire_distincte h) (paire_distincte h')
  have k := hr false true
  have hd : σ false ≠ σ true := fun e => Bool.false_ne_true (hσ e)
  cases hf : σ false <;> cases ht : σ true
  · exact absurd (hf.trans ht.symm) hd
  · rw [hf, ht] at k
    exact k
  · rw [hf, ht] at k
    exact Iff.trans k (retour x' y' h').symm
  · exact absurd (hf.trans ht.symm) hd

/-! ### La ligne est régulière, mais elle a des extrémités -/

/-- Un groupe fini rangé en ligne se numérote dans l'ordre. -/
theorem ligne_rangee {S : Type} [Finite S] {r : Relations (fun _ : Unit => Bool) S}
    (hS : ligne.admet S r) {n : ℕ} (hn : Nat.card S = n) :
    ∃ e : S ≃ Fin n, ∀ x y, r () (paire x y) ↔ e x < e y := by
  classical
  have : Fintype S := Fintype.ofFinite S
  let c : S → ℕ := fun x => (Finset.univ.filter fun z => r () (paire z x)).card
  have h1 : ∀ x y, r () (paire x y) → c x < c y := fun x y h =>
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun z hz =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ z, hS.2.1 z x y (Finset.mem_filter.mp hz).2 h⟩).mpr
      ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩, fun hx =>
        hS.1 x (Finset.mem_filter.mp hx).2⟩)
  have h2 : ∀ x, c x < n := by
    intro x
    have h : c x < (Finset.univ : Finset S).card :=
      Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.subset_univ _)).mpr
        ⟨x, Finset.mem_univ x, fun hx => hS.1 x (Finset.mem_filter.mp hx).2⟩)
    rwa [Finset.card_univ, ← Nat.card_eq_fintype_card, hn] at h
  have h3 : ∀ x y, r () (paire x y) ↔ c x < c y := by
    intro x y
    refine ⟨h1 x y, fun h => ?_⟩
    rcases hS.2.2 x y with h' | h' | h'
    · exact h'
    · rw [h'] at h
      exact absurd h (lt_irrefl _)
    · exact absurd (h1 y x h') (not_lt.mpr h.le)
  let e : S → Fin n := fun x => ⟨c x, h2 x⟩
  have inj : Function.Injective e := by
    intro x y hxy
    have h : c x = c y := congrArg Fin.val hxy
    rcases hS.2.2 x y with h' | h' | h'
    · exact absurd h (h1 x y h').ne
    · exact h'
    · exact absurd h (h1 y x h').ne'
  have bij : Function.Bijective e := inj.bijective_of_nat_card_le (by rw [Nat.card_fin, hn])
  exact ⟨Equiv.ofBijective e bij, h3⟩

/-- Deux groupes finis de même taille, rangés en ligne, se portent l'un sur l'autre dans l'ordre. -/
theorem ligne_portee {S T : Type} [Finite S] (e : S ≃ T) {r : Relations (fun _ : Unit => Bool) S}
    {r' : Relations (fun _ : Unit => Bool) T} (hS : ligne.admet S r) (hT : ligne.admet T r') :
    ∃ f : S ≃ T, ∀ x y, r () (paire x y) ↔ r' () (paire (f x) (f y)) := by
  have : Finite T := Finite.of_equiv S e
  obtain ⟨g, h1⟩ := ligne_rangee hS rfl
  obtain ⟨g', h2⟩ := ligne_rangee hT (Nat.card_congr e).symm
  refine ⟨g.trans g'.symm, fun x y => ?_⟩
  rw [h1, h2]
  simp

/-- La loi de la ligne est régulière : tout groupe de n marques y est disposé comme tout
autre groupe de n marques. -/
theorem ligne_reguliere : Reguliere ligne := by
  rintro S T r r' hS hT _ ⟨e⟩
  obtain ⟨f, hf⟩ := ligne_portee e hS hT
  refine ⟨⟨f, f.injective, fun k v => ?_⟩⟩
  rw [paire_de v, paire_vers]
  exact hf (v false) (v true)

/-- Et elle est inépuisable : toute multitude peut se ranger en ligne. Cela dépend de l'axiome du
choix, par le théorème de Zermelo. -/
theorem ligne_inepuisable : Inepuisable ligne := by
  intro S
  obtain ⟨o, _⟩ := exists_wellFoundedLT S
  exact ⟨fun _ v => v false < v true, fun x h => lt_irrefl x h, fun _ _ _ h h' => lt_trans h h',
    fun x y => lt_trichotomy x y⟩

/-- Deux marques, dont l'une vient avant l'autre. -/
theorem deux_en_ligne :
    ligne.admet Bool fun _ v => v false = false ∧ v true = true := by
  refine ⟨fun x hx => ?_, fun x y z h1 h2 => ⟨h1.1, h2.2⟩, fun x y => ?_⟩
  · exact Bool.false_ne_true (Eq.trans (Eq.symm hx.1) hx.2)
  · cases x <;> cases y
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl rfl)

/-- Mais elle n'est pas parfaite : dans une paire, l'une des deux marques vient la première, et on
ne peut pas la porter à la place de l'autre. -/
theorem ligne_pas_parfaite : ¬ Parfaite ligne := by
  intro h
  have k := (pas_de_continu_parfait_dyadique h deux_en_ligne Bool.false_ne_true
    (Ne.symm Bool.false_ne_true)).mp ⟨rfl, rfl⟩
  exact Bool.false_ne_true (Eq.symm k.1)

/-- La série où des membres se suivent immédiatement (enquête E017) n'est pas régulière : une paire
de voisins y diffère d'une paire de membres qui ne le sont pas. -/
theorem serie_irreguliere : ¬ Reguliere serie := by
  intro h
  let r : Relations (fun _ : Bool => Bool) Bool := fun _ v => v false = false ∧ v true = true
  let r' : Relations (fun _ : Bool => Bool) Bool :=
    fun k v => cond k False (v false = false ∧ v true = true)
  have hr : serie.admet Bool r := ⟨deux_en_ligne, fun _ _ h1 => h1, fun x y z _ h2 =>
    Bool.false_ne_true (Eq.trans (Eq.symm h2.2.1) h2.1.2)⟩
  have hr' : serie.admet Bool r' :=
    ⟨deux_en_ligne, fun _ _ h1 => False.elim h1, fun _ _ _ h1 => False.elim h1⟩
  obtain ⟨f⟩ := h Bool Bool r r' hr hr' inferInstance ⟨Equiv.refl _⟩
  exact (f.garde true (paire false true)).mp ⟨rfl, rfl⟩

/-! ### L'anneau est parfait -/

/-- Ouvrir l'anneau au point x : x vient le premier, puis les autres dans l'ordre où on les
rencontre en tournant. -/
def ouvert {S : Type} (r : Relations (fun _ : Unit => Place3) S) (x : S) :
    Relations (fun _ : Unit => Bool) S :=
  fun _ v => (v false = x ∧ v true ≠ x) ∨ r () (triple x (v false) (v true))

/-- L'anneau ouvert en un point est une ligne. -/
theorem ouvert_ligne {S : Type} {r : Relations (fun _ : Unit => Place3) S}
    (hS : anneau.admet S r) (x : S) : ligne.admet S (ouvert r x) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro y (⟨h1, h2⟩ | h)
    · exact h2 h1
    · exact (anneau_trois hS h).2.1 rfl
  · rintro y z w (⟨h1, h2⟩ | h) (⟨h3, h4⟩ | h')
    · exact absurd h3 h2
    · exact Or.inl ⟨h1, (anneau_trois hS h').2.2⟩
    · exact absurd h3 (anneau_trois hS h).2.2
    · exact Or.inr (hS.2.2.1 x y z w h h')
  · intro y z
    by_cases e : y = z
    · exact Or.inr (Or.inl e)
    · by_cases ey : y = x
      · exact Or.inl (Or.inl ⟨ey, fun ez => e (Eq.trans ey (Eq.symm ez))⟩)
      · by_cases ez : z = x
        · exact Or.inr (Or.inr (Or.inl ⟨ez, ey⟩))
        · rcases hS.2.2.2 x y z (Ne.symm ey) e ez with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inr (Or.inr (hS.1 _ _ _ (hS.1 _ _ _ h))))

theorem ouvert_suite {S : Type} {r : Relations (fun _ : Unit => Place3) S}
    (hS : anneau.admet S r) {x u v w : S} (h1 : ouvert r x () (paire u v))
    (h2 : ouvert r x () (paire v w)) : r () (triple u v w) := by
  rcases h1 with ⟨e, hv⟩ | h1
  · rcases h2 with ⟨e', _⟩ | h2
    · exact absurd e' hv
    · have e1 : u = x := e
      rw [e1]
      exact h2
  · rcases h2 with ⟨e', _⟩ | h2
    · exact absurd e' (anneau_trois hS h1).2.2
    · have a1 : r () (triple v x u) := hS.1 _ _ _ (hS.1 _ _ _ h1)
      have a2 : r () (triple v w x) := hS.1 _ _ _ h2
      exact hS.1 _ _ _ (hS.1 _ _ _ (hS.2.2.1 v w x u a2 a1))

/-- Trois marques se suivent en tournant si et seulement si, l'anneau une fois ouvert, elles se
suivent à un tour près. -/
theorem anneau_ssi {S : Type} {r : Relations (fun _ : Unit => Place3) S}
    (hS : anneau.admet S r) (x u v w : S) : r () (triple u v w) ↔
      (ouvert r x () (paire u v) ∧ ouvert r x () (paire v w)) ∨
      (ouvert r x () (paire v w) ∧ ouvert r x () (paire w u)) ∨
      (ouvert r x () (paire w u) ∧ ouvert r x () (paire u v)) := by
  have hl := ouvert_ligne hS x
  constructor
  · intro h
    obtain ⟨d1, d2, d3⟩ := anneau_trois hS h
    have non := hS.2.1 u v w h
    rcases hl.2.2 u v with h1 | h1 | h1
    · rcases hl.2.2 v w with h2 | h2 | h2
      · exact Or.inl ⟨h1, h2⟩
      · exact absurd h2 d2
      · rcases hl.2.2 w u with h3 | h3 | h3
        · exact Or.inr (Or.inr ⟨h3, h1⟩)
        · exact absurd h3 d3
        · exact absurd (hS.1 _ _ _ (ouvert_suite hS h3 h2)) non
    · exact absurd h1 d1
    · rcases hl.2.2 v w with h2 | h2 | h2
      · rcases hl.2.2 w u with h3 | h3 | h3
        · exact Or.inr (Or.inl ⟨h2, h3⟩)
        · exact absurd h3 d3
        · exact absurd (hS.1 _ _ _ (hS.1 _ _ _ (ouvert_suite hS h1 h3))) non
      · exact absurd h2 d2
      · exact absurd (ouvert_suite hS h2 h1) non
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ouvert_suite hS h1 h2
    · exact hS.1 _ _ _ (hS.1 _ _ _ (ouvert_suite hS h1 h2))
    · exact hS.1 _ _ _ (ouvert_suite hS h1 h2)

/-- Deux groupes finis de même taille, sur l'anneau, se portent l'un sur l'autre, et l'on peut
choisir où va l'une des marques. -/
theorem anneau_porte {S T : Type} [Finite S] (e : S ≃ T)
    {r : Relations (fun _ : Unit => Place3) S} {r' : Relations (fun _ : Unit => Place3) T}
    (hS : anneau.admet S r) (hT : anneau.admet T r') (x : S) (y : T) :
    ∃ f : Passage r r', f.vers x = y := by
  obtain ⟨f, hf⟩ := ligne_portee e (ouvert_ligne hS x) (ouvert_ligne hT y)
  refine ⟨⟨f, f.injective, fun k v => ?_⟩, ?_⟩
  · rw [triple_de v, triple_vers]
    refine (anneau_ssi hS x _ _ _).trans (Iff.trans ?_ (anneau_ssi hT y _ _ _).symm)
    rw [hf, hf, hf]
  · change f x = y
    by_contra h
    obtain ⟨z, hz⟩ := f.surjective y
    have h1 : ouvert r' y () (paire (f z) (f x)) := Or.inl ⟨hz, h⟩
    rcases (hf z x).mpr h1 with ⟨_, h2⟩ | h2
    · exact h2 rfl
    · exact (anneau_trois hS h2).2.2 rfl

/-- La loi de l'anneau est parfaite : aucune marque n'y est d'exception, dans aucun groupe. -/
theorem anneau_parfait : Parfaite anneau := by
  constructor
  · rintro S T r r' hS hT _ ⟨e⟩
    by_cases h : Nonempty S
    · obtain ⟨x⟩ := h
      obtain ⟨f, _⟩ := anneau_porte e hS hT x (e x)
      exact ⟨f⟩
    · exact ⟨⟨e, e.injective, fun _ v => absurd ⟨v Place3.un⟩ h⟩⟩
  · intro S r hS _ x y
    exact anneau_porte (Equiv.refl S) hS hS x y

/-- Une ligne se referme en anneau : après le dernier vient le premier. -/
theorem refermer {S : Type} {r : Relations (fun _ : Unit => Bool) S} (h : ligne.admet S r) :
    anneau.admet S fun _ w =>
      let v : Place3 → Place3 → Prop := fun p q => r () (paire (w p) (w q))
      (v .un .deux ∧ v .deux .trois) ∨ (v .deux .trois ∧ v .trois .un) ∨
        (v .trois .un ∧ v .un .deux) := by
  have sens : ∀ x y, r () (paire x y) → r () (paire y x) → False :=
    fun x y h1 h2 => h.1 x (h.2.1 _ _ _ h1 h2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro x y z (h1 | h1 | h1)
    · exact Or.inr (Or.inr h1)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
  · rintro x y z (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) (⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩) <;>
      first
        | exact sens _ _ h1 h3
        | exact sens _ _ h1 h4
        | exact sens _ _ h2 h3
        | exact sens _ _ h2 h4
  · rintro x y z w (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) (⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩)
    · exact Or.inl ⟨h1, h.2.1 _ _ _ h2 h4⟩
    · exact Or.inr (Or.inl ⟨h.2.1 _ _ _ h2 h3, h4⟩)
    · exact Or.inr (Or.inr ⟨h3, h1⟩)
    · exact (sens _ _ h2 h3).elim
    · exact Or.inr (Or.inl ⟨h.2.1 _ _ _ h1 h3, h4⟩)
    · exact (sens _ _ h2 h4).elim
    · exact (sens _ _ h1 h3).elim
    · exact Or.inr (Or.inr ⟨h4, h2⟩)
    · exact Or.inr (Or.inr ⟨h3, h2⟩)
  · intro x y z d1 d2 d3
    rcases h.2.2 x y with a1 | a1 | a1
    · rcases h.2.2 y z with a2 | a2 | a2
      · exact Or.inl (Or.inl ⟨a1, a2⟩)
      · exact absurd a2 d2
      · rcases h.2.2 z x with a3 | a3 | a3
        · exact Or.inl (Or.inr (Or.inr ⟨a3, a1⟩))
        · exact absurd a3 d3
        · exact Or.inr (Or.inr (Or.inr ⟨a3, a2⟩))
    · exact absurd a1 d1
    · rcases h.2.2 y z with a2 | a2 | a2
      · rcases h.2.2 z x with a3 | a3 | a3
        · exact Or.inl (Or.inr (Or.inl ⟨a2, a3⟩))
        · exact absurd a3 d3
        · exact Or.inr (Or.inr (Or.inl ⟨a1, a3⟩))
      · exact absurd a2 d2
      · exact Or.inr (Or.inl ⟨a2, a1⟩)

/-- La loi de l'anneau est inépuisable elle aussi. -/
theorem anneau_inepuisable : Inepuisable anneau := by
  intro S
  obtain ⟨r, hr⟩ := ligne_inepuisable S
  exact ⟨_, refermer hr⟩

/-- Celle d'une simple collection l'est aussi, puisqu'il n'y a là aucune relation. La perfection ne
donne donc pas l'anneau à elle seule : il faut encore que la relation dise quelque chose. -/
theorem collection_parfaite : Parfaite collection := by
  classical
  constructor
  · rintro S T r r' _ _ _ ⟨e⟩
    exact ⟨⟨e, e.injective, fun k => k.elim⟩⟩
  · intro S r _ _ x y
    exact ⟨⟨Equiv.swap x y, (Equiv.swap x y).injective, fun k => k.elim⟩,
      Equiv.swap_apply_left x y⟩

/-! ### La loi et la collection -/

/-- Dans une collection, aucun membre n'est d'exception si l'on peut porter toute la collection sur
elle-même, sans changer aucune relation, de façon à mettre chacun à la place de chaque autre. -/
def SansException {S : Type} (r : Relations a S) : Prop :=
  ∀ x y : S, ∃ f : Passage r r, Function.Surjective f.vers ∧ f.vers x = y

/-- Les nombres entiers dans leur ordre, sans premier ni dernier. -/
def entiers : Relations (fun _ : Unit => Bool) ℤ := fun _ v => v false < v true

/-- Les nombres 0, 1, 2, … dans leur ordre. -/
def naturels : Relations (fun _ : Unit => Bool) ℕ := fun _ v => v false < v true

/-- Les entiers obéissent à la loi de la ligne. -/
theorem entiers_en_ligne : ligne.admet ℤ entiers :=
  ⟨fun x h => lt_irrefl x h, fun _ _ _ h h' => lt_trans h h', fun x y => lt_trichotomy x y⟩

/-- Parmi 0, 1, 2, …, le premier est d'exception. Peirce, vers 1895 (NEM 3:43) : « the first member
has not the same relationships as the others ». -/
theorem premier_exception : ¬ SansException naturels := by
  intro h
  obtain ⟨f, hs, hf⟩ := h 0 1
  obtain ⟨n, hn⟩ := hs 0
  have h1 : 0 < n := Nat.pos_of_ne_zero fun e => by
    rw [e, hf] at hn
    exact Nat.one_ne_zero hn
  have h2 : f.vers 0 < f.vers n := (f.garde () (paire 0 n)).mp h1
  rw [hn] at h2
  exact Nat.not_lt_zero _ h2

/-- L'exception disparaît si l'on prolonge la suite sans fin en arrière. Elle n'était donc pas dans
la loi, mais dans la collection. La loi de la ligne, elle, laisse toujours possible un groupe qui a
un premier (`ligne_pas_parfaite`). -/
theorem entiers_sans_exception : SansException entiers := by
  intro x y
  refine ⟨⟨fun n => n + (y - x), fun m n h => ?_, fun _ v => ?_⟩, fun n => ⟨n - (y - x), ?_⟩, ?_⟩
  · have h' : m + (y - x) = n + (y - x) := h
    omega
  · change v false < v true ↔ v false + (y - x) < v true + (y - x)
    omega
  · change n - (y - x) + (y - x) = n
    omega
  · change x + (y - x) = y
    omega

end LoiGenerale

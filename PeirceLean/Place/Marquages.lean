import PeirceLean.Place.Ligne

/-!
  Les façons de marquer des points sur la ligne ne sont pas plus nombreuses que ses points.
  Enquête E013.
-/

namespace Place

/-- Un marquage : un groupe de points de L qui forme une multitude, c'est-à-dire un
ensemble. -/
def Marquage (L : Type 1) : Type 1 := {S : Set L // Small.{0} S}

/-- Une collection qui n'est pas un ensemble, mais n'a pas plus d'individus qu'il n'y a
d'ordinaux, en a autant qu'il y a d'ordinaux. -/
theorem autant_que_les_ordinaux {L : Type 1} (hL : ¬ Small.{0} L)
    (pL : Nonempty (L ↪ Ordinal.{0})) : Nonempty (L ≃ Ordinal.{0}) := by
  obtain ⟨e⟩ := pL
  have hb : ¬ BddAbove (Set.range e) := by
    intro h
    apply hL
    haveI : Small.{0} (Set.range e) := Ordinal.bddAbove_iff_small.mp h
    exact small_map (Equiv.ofInjective e e.injective)
  exact ⟨(Equiv.ofInjective e e.injective).trans
    (Ordinal.enumOrdOrderIso (Set.range e) hb).symm.toEquiv⟩

/-- Il n'y a pas plus de marquages que de points : « the collection of possible ways of
distributing the individuals » égale la collection elle-même (NEM 3:86), si l'on ne compte
que les répartitions qu'on peut actualiser. -/
theorem marquages_egaux {L : Type 1} (hL : ¬ Small.{0} L) (pL : Nonempty (L ↪ Ordinal.{0})) :
    Nonempty (Marquage L ≃ L) := by
  obtain ⟨e⟩ := autant_que_les_ordinaux hL pL
  have hborne : ∀ S : Marquage L, ∃ α : Ordinal.{0}, ∀ x ∈ S.1, e x < α := by
    intro S
    haveI : Small.{0} S.1 := S.2
    haveI : Small.{0} (e '' S.1) := small_image e S.1
    obtain ⟨β, hβ⟩ := Ordinal.bddAbove_of_small (s := e '' S.1)
    exact ⟨Order.succ β, fun x hx => Order.lt_succ_of_le (hβ ⟨x, hx, rfl⟩)⟩
  choose r hr using hborne
  have hetage : ∀ α : Ordinal.{0}, Small.{0} {S : Marquage L | r S = α} := by
    intro α
    haveI : Small.{0} {x : L // e x < α} :=
      small_of_injective (β := Set.Iio α) (f := fun x => ⟨e x.1, x.2⟩) fun x y h =>
        Subtype.ext (e.injective (congrArg Subtype.val h))
    refine small_of_injective (β := Set {x : L // e x < α})
      (f := fun S => {x | x.1 ∈ S.1.1}) fun S T h => ?_
    apply Subtype.ext
    apply Subtype.ext
    ext x
    have hS : r S.1 = α := S.2
    have hT : r T.1 = α := T.2
    constructor
    · intro hx
      have hlt : e x < α := hS ▸ hr S.1 x hx
      have h1 : (⟨x, hlt⟩ : {x : L // e x < α}) ∈ {x : {x : L // e x < α} | x.1 ∈ S.1.1} := hx
      have h2 : (⟨x, hlt⟩ : {x : L // e x < α}) ∈ {x : {x : L // e x < α} | x.1 ∈ T.1.1} := by
        have h' : {x : {x : L // e x < α} | x.1 ∈ S.1.1} = {x | x.1 ∈ T.1.1} := h
        rw [← h']
        exact h1
      exact h2
    · intro hx
      have hlt : e x < α := hT ▸ hr T.1 x hx
      have h1 : (⟨x, hlt⟩ : {x : L // e x < α}) ∈ {x : {x : L // e x < α} | x.1 ∈ T.1.1} := hx
      have h2 : (⟨x, hlt⟩ : {x : L // e x < α}) ∈ {x : {x : L // e x < α} | x.1 ∈ S.1.1} := by
        have h' : {x : {x : L // e x < α} | x.1 ∈ S.1.1} = {x | x.1 ∈ T.1.1} := h
        rw [h']
        exact h1
      exact h2
  obtain ⟨g⟩ := existe_rang_etages r hetage
  refine Function.Embedding.antisymm (g.trans e.symm.toEmbedding)
    ⟨fun x => ⟨{x}, small_single x⟩, fun x y h => ?_⟩
  have h1 : ({x} : Set L) = {y} := congrArg Subtype.val h
  exact Set.singleton_injective h1

/-- En particulier sur la ligne où il y a toujours de la place. -/
theorem marquages_de_la_ligne : Nonempty (Marquage Ligne ≃ Ligne) :=
  marquages_egaux (place_donc_supermultitude _ ligne_a_de_la_place) ligne_mesuree

/-- Ce que devient alors la preuve de Peirce. Si chaque marquage est affecté à un point, la
sous-collection diagonale, son « alpha d″ », existe bien ; mais elle ne peut pas être marquée.
Elle reste générale. -/
theorem diagonale_non_marquable {L : Type 1} (f : L → Marquage L)
    (hf : Function.Surjective f) : ¬ Small.{0} {x | x ∉ (f x).1} := by
  intro h
  obtain ⟨a, ha⟩ := hf ⟨{x | x ∉ (f x).1}, h⟩
  have h1 : (f a).1 = {x | x ∉ (f x).1} := congrArg Subtype.val ha
  have h2 : a ∉ (f a).1 := by
    intro h3
    have h4 : a ∈ {x | x ∉ (f x).1} := by
      rw [← h1]
      exact h3
    exact h4 h3
  apply h2
  rw [h1]
  exact h2

/-- Les répartitions quelconques, elles, sont toujours plus nombreuses que les points. -/
theorem repartitions_plus_nombreuses {L : Type 1} (f : L → Set L) : ¬ Function.Surjective f :=
  Function.cantor_surjective f

end Place

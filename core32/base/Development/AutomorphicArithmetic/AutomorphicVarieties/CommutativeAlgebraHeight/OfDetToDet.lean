import Development.AutomorphicArithmetic.AutomorphicVarieties.WeilGroupCharacters.RepAlg
import Development.AutomorphicArithmetic.IntegralCasts.CapelliIdentities.UnopSMul

noncomputable section

open TensorProduct IsLocalRing

namespace UpperTheory.V.W

namespace Det

variable {n : ℕ} {A E : Type} [CommRing A] [Ring E] [Algebra A E] (D : Det n A E)

def val : E →* A := (D.D A).comp (Algebra.TensorProduct.includeRight : E →ₐ[A] A ⊗[A] E).toMonoidHom

def chiS (S : Type) [CommRing S] [Algebra A S] (y : S ⊗[A] E) : Polynomial S :=
  D.D (Polynomial S) (Polynomial.X ⊗ₜ 1 -
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom A S (Polynomial S)) (AlgHom.id A E) y)

def gen {ι : Type} [Fintype ι] (x : ι → E) : MvPolynomial ι A ⊗[A] E := ∑ a, MvPolynomial.X a ⊗ₜ x a

def poly {ι : Type} [Fintype ι] (x : ι → E) : MvPolynomial ι A := D.D _ (gen x)

def chElt {k : ℕ} (x : Fin k → E) (α : Fin k →₀ ℕ) : E :=
  TensorProduct.lid A E ((MvPolynomial.lcoeff A α).rTensor E
    (Polynomial.aeval (gen (A := A) x) (D.chiS (MvPolynomial (Fin k) A) (gen x))))

def CH : TwoSidedIdeal E := TwoSidedIdeal.span {z | ∃ (k : ℕ) (x : Fin k → E) (α : Fin k →₀ ℕ), z = D.chElt x α}

def IsCH : Prop := D.CH = ⊥

def ker : TwoSidedIdeal E := TwoSidedIdeal.mk'
  {x | ∀ (S : Type) [CommRing S] [Algebra A S] (y u v : S ⊗[A] E), D.D S (y + u * (1 ⊗ₜ x) * v) = D.D S y}
  (fun S _ _ y u v => by simp)
  (fun {x x'} h h' S _ _ y u v => by
    rw [tmul_add, mul_add, add_mul, ← add_assoc, h' S, h S])
  (fun {x} h S _ _ y u v => by
    rw [tmul_neg, mul_neg, ← neg_mul]; exact h S y (-u) v)
  (fun {x z} h S _ _ y u v => by
    have : ((1 : S) ⊗ₜ[A] (x * z)) = (1 ⊗ₜ x) * (1 ⊗ₜ z) := by simp
    rw [this, ← mul_assoc]; exact h S y _ v)
  (fun {x z} h S _ _ y u v => by
    have : ((1 : S) ⊗ₜ[A] (x * z)) = (1 ⊗ₜ x) * (1 ⊗ₜ z) := by simp
    rw [this, ← mul_assoc, mul_assoc (u * _)]; exact h S y u _)

theorem mem_ker {x : E} : x ∈ D.ker ↔ ∀ (S : Type) [CommRing S] [Algebra A S] (y u v : S ⊗[A] E),
    D.D S (y + u * (1 ⊗ₜ x) * v) = D.D S y := TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

def repS {ι : Type} [Fintype ι] [DecidableEq ι] (r : E →ₐ[A] Matrix ι ι A) (S : Type) [CommRing S] [Algebra A S] :
    S ⊗[A] E →ₐ[S] Matrix ι ι S :=
  Algebra.TensorProduct.lift (Algebra.ofId S _) ((Algebra.ofId A S).mapMatrix.comp r)
    fun s _ => Algebra.commute_algebraMap_left s _

theorem repS_tmul {ι : Type} [Fintype ι] [DecidableEq ι] (r : E →ₐ[A] Matrix ι ι A) (S : Type) [CommRing S]
    [Algebra A S] (s : S) (x : E) : repS r S (s ⊗ₜ x) = s • (r x).map (algebraMap A S) := by
  exact (Algebra.TensorProduct.lift_tmul _ _ _ s x).trans (Algebra.smul_def _ _).symm

def ofRep {ι : Type} [Fintype ι] [DecidableEq ι] (h : Fintype.card ι = n) (r : E →ₐ[A] Matrix ι ι A) :
    Det n A E where
  D S _ _ := Matrix.detMonoidHom.comp (repS r S).toMonoidHom
  nat S T _ _ _ _ φ x := by
    have : repS r T (Algebra.TensorProduct.map φ (AlgHom.id A E) x) = φ.toRingHom.mapMatrix (repS r S x) := by
      induction x with
      | zero => simp
      | tmul s y => ext a b; simp [repS_tmul]
      | add a b ha hb => simp only [map_add, ha, hb]
    exact (congrArg Matrix.det this).trans (RingHom.map_det φ.toRingHom _).symm
  homog S _ _ s x := by
    show (repS r S (s • x)).det = s ^ n * (repS r S x).det
    rw [map_smul, Matrix.det_smul, h]

def cancel (A E B S : Type) [CommRing A] [Ring E] [Algebra A E] [CommRing B] [Algebra A B] [CommRing S]
    [Algebra B S] [Algebra A S] [IsScalarTower A B S] : S ⊗[B] (B ⊗[A] E) →ₐ[S] S ⊗[A] E :=
  Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft
    (Algebra.TensorProduct.map (Algebra.ofId B S) (AlgHom.id A E)) fun s y =>
      Algebra.commute_algebraMap_left s _

theorem cancel_tmul (B S : Type) [CommRing B] [Algebra A B] [CommRing S]
    [Algebra B S] [Algebra A S] [IsScalarTower A B S] (s : S) (b : B) (x : E) :
    cancel A E B S (s ⊗ₜ (b ⊗ₜ x)) = (s * algebraMap B S b) ⊗ₜ x := by
  refine (Algebra.TensorProduct.lift_tmul _ _ _ s (b ⊗ₜ x)).trans ?_
  simp [Algebra.ofId_apply]

def baseChange (B : Type) [CommRing B] [Algebra A B] : Det n B (B ⊗[A] E) where
  D S _ _ :=
    letI : Algebra A S := ((algebraMap B S).comp (algebraMap A B)).toAlgebra
    haveI : IsScalarTower A B S := .of_algebraMap_eq fun _ => rfl
    (D.D S).comp (cancel A E B S).toMonoidHom
  nat S T _ _ _ _ φ x := by
    letI : Algebra A S := ((algebraMap B S).comp (algebraMap A B)).toAlgebra
    haveI : IsScalarTower A B S := .of_algebraMap_eq fun _ => rfl
    letI : Algebra A T := ((algebraMap B T).comp (algebraMap A B)).toAlgebra
    haveI : IsScalarTower A B T := .of_algebraMap_eq fun _ => rfl
    have : cancel A E B T (Algebra.TensorProduct.map φ (AlgHom.id B _) x) =
        Algebra.TensorProduct.map (φ.restrictScalars A) (AlgHom.id A E) (cancel A E B S x) := by
      induction x with
      | zero => simp
      | tmul s y =>
        induction y with
        | zero => simp
        | tmul b z => simp [cancel_tmul]
        | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
      | add a b ha hb => simp only [map_add, ha, hb]
    exact (congrArg (D.D T) this).trans (D.nat S T (φ.restrictScalars A) _)
  homog S _ _ s x := by
    letI : Algebra A S := ((algebraMap B S).comp (algebraMap A B)).toAlgebra
    haveI : IsScalarTower A B S := .of_algebraMap_eq fun _ => rfl
    exact (congrArg (D.D S) (map_smul (cancel A E B S) s x)).trans (D.homog S s _)

theorem ext' {D D' : Det n A E} (h : ∀ (S : Type) [CommRing S] [Algebra A S] (x), D.D S x = D'.D S x) : D = D' := by
  cases D; cases D'; congr; funext S _ _; exact MonoidHom.ext (h S)

end Det

section Grp

variable (A G S : Type) [CommRing A] [Group G] [CommRing S] [Algebra A S]

def toT : MonoidAlgebra S G →ₐ[S] S ⊗[A] MonoidAlgebra A G :=
  MonoidAlgebra.lift S _ G ((Algebra.TensorProduct.includeRight :
    MonoidAlgebra A G →ₐ[A] S ⊗[A] MonoidAlgebra A G).toMonoidHom.comp (MonoidAlgebra.of A G))

def ofT : S ⊗[A] MonoidAlgebra A G →ₐ[S] MonoidAlgebra S G :=
  Algebra.TensorProduct.lift (Algebra.ofId S _) (MonoidAlgebra.mapAlgHom G (Algebra.ofId A S))
    fun s _ => Algebra.commute_algebraMap_left s _

variable {A G S}

theorem toT_single (g : G) (s : S) : toT A G S (MonoidAlgebra.single g s) = s ⊗ₜ MonoidAlgebra.single g 1 := by
  simp [toT, smul_tmul']

theorem ofT_tmul (s : S) (x : MonoidAlgebra A G) :
    ofT A G S (s ⊗ₜ x) = s • MonoidAlgebra.mapRingHom G (algebraMap A S) x := by
  exact (Algebra.TensorProduct.lift_tmul _ _ _ s x).trans (Algebra.smul_def _ _).symm

theorem ofT_toT (x : MonoidAlgebra S G) : ofT A G S (toT A G S x) = x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single g s => simp [toT_single, ofT_tmul]

end Grp

namespace GDet

variable {n : ℕ} {A G : Type} [CommRing A] [Group G]

def toDet (D : GDet n A G) : Det n A (MonoidAlgebra A G) where
  D S _ _ := (D.D S).comp (ofT A G S).toMonoidHom
  nat S T _ _ _ _ ψ x := by
    have h1 : ofT A G T (Algebra.TensorProduct.map ψ (AlgHom.id A _) x) =
        MonoidAlgebra.mapRingHom G (ψ : S →+* T) (ofT A G S x) := by
      induction x with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul s y => ext g; simp [ofT_tmul]
    exact (congrArg (D.D T) h1).trans (D.nat S T ψ _)
  homog S _ _ s x := (congrArg (D.D S) (map_smul (ofT A G S) s x)).trans (D.homog S s _)

def ofDet (D : Det n A (MonoidAlgebra A G)) : GDet n A G where
  D S _ _ := (D.D S).comp (toT A G S).toMonoidHom
  nat S T _ _ _ _ ψ x := by
    have : toT A G T (MonoidAlgebra.mapRingHom G (ψ : S →+* T) x) =
        Algebra.TensorProduct.map ψ (AlgHom.id A _) (toT A G S x) := by
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | single g s => rw [MonoidAlgebra.mapRingHom_single, toT_single, toT_single]; rfl
    exact (congrArg (D.D T) this).trans (D.nat S T ψ _)
  homog S _ _ s x := (congrArg (D.D S) (map_smul (toT A G S) s x)).trans (D.homog S s _)

theorem ofDet_toDet (D : GDet n A G) : ofDet D.toDet = D :=
  GDet.ext fun S _ _ x => congrArg (D.D S) (ofT_toT (A := A) x)

variable [IsLocalRing A] [TopologicalSpace G]

end GDet

end UpperTheory.V.W


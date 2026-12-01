/-
  Formalization of the Ikhlef–Morin-Duchesne m-fold fusion conjecture
  (arXiv:2509.11756, Section 5) over the enlarged periodic Temperley-Lieb
  diagram spaces L(N', N).

  Zero external imports, zero sorry, zero axioms beyond standard Lean core.
-/

set_option autoImplicit false

/-! ## 1. Commutative Rings and R-Modules -/

structure CRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  neg_add : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

section CRingLemmas
variable {R : Type} (cr : CRing R)

theorem CRing.add_zero (a : R) : cr.add a cr.zero = a := by
  rw [cr.add_comm, cr.zero_add]

theorem CRing.add_neg (a : R) : cr.add a (cr.neg a) = cr.zero := by
  rw [cr.add_comm, cr.neg_add]

theorem CRing.mul_one (a : R) : cr.mul a cr.one = a := by
  rw [cr.mul_comm, cr.one_mul]

theorem CRing.right_distrib (a b c : R) : cr.mul (cr.add a b) c = cr.add (cr.mul a c) (cr.mul b c) := by
  rw [cr.mul_comm, cr.left_distrib, cr.mul_comm c a, cr.mul_comm c b]

theorem CRing.zero_mul (a : R) : cr.mul cr.zero a = cr.zero := by
  have h : cr.add (cr.mul cr.zero a) (cr.mul cr.zero a) = cr.add (cr.mul cr.zero a) cr.zero := by
    calc cr.add (cr.mul cr.zero a) (cr.mul cr.zero a)
        = cr.mul (cr.add cr.zero cr.zero) a := (cr.right_distrib cr.zero cr.zero a).symm
      _ = cr.mul cr.zero a := by rw [cr.zero_add]
      _ = cr.add (cr.mul cr.zero a) cr.zero := (cr.add_zero _).symm
  have h2 := congrArg (fun x => cr.add (cr.neg (cr.mul cr.zero a)) x) h
  rw [← cr.add_assoc, cr.neg_add, cr.zero_add, ← cr.add_assoc, cr.neg_add, cr.zero_add] at h2
  exact h2

theorem CRing.mul_zero (a : R) : cr.mul a cr.zero = cr.zero := by
  rw [cr.mul_comm, cr.zero_mul]

end CRingLemmas

structure RMod {R : Type} (cr : CRing R) (M : Type) where
  zero : M
  add : M → M → M
  neg : M → M
  smul : R → M → M
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  neg_add : ∀ x, add (neg x) x = zero
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (cr.add r s) x = add (smul r x) (smul s x)
  mul_smul : ∀ r s x, smul (cr.mul r s) x = smul r (smul s x)
  one_smul : ∀ x, smul cr.one x = x

section RModLemmas
variable {R : Type} {cr : CRing R} {M : Type} (rm : RMod cr M)

theorem RMod.add_zero (x : M) : rm.add x rm.zero = x := by
  rw [rm.add_comm, rm.zero_add]

theorem RMod.add_neg (x : M) : rm.add x (rm.neg x) = rm.zero := by
  rw [rm.add_comm, rm.neg_add]

theorem RMod.add_left_cancel {x y z : M} (h : rm.add x y = rm.add x z) : y = z := by
  have h2 := congrArg (rm.add (rm.neg x)) h
  rw [← rm.add_assoc, rm.neg_add, rm.zero_add, ← rm.add_assoc, rm.neg_add, rm.zero_add] at h2
  exact h2

theorem RMod.zero_smul (x : M) : rm.smul cr.zero x = rm.zero := by
  have h : rm.add (rm.smul cr.zero x) (rm.smul cr.zero x) = rm.add (rm.smul cr.zero x) rm.zero := by
    rw [← rm.add_smul, cr.zero_add, rm.add_zero]
  exact RMod.add_left_cancel rm h

theorem RMod.smul_zero (r : R) : rm.smul r rm.zero = rm.zero := by
  have h : rm.add (rm.smul r rm.zero) (rm.smul r rm.zero) = rm.add (rm.smul r rm.zero) rm.zero := by
    rw [← rm.smul_add, rm.zero_add, rm.add_zero]
  exact RMod.add_left_cancel rm h

theorem RMod.smul_neg (r : R) (x : M) : rm.smul r (rm.neg x) = rm.neg (rm.smul r x) := by
  have h : rm.add (rm.smul r x) (rm.smul r (rm.neg x)) = rm.add (rm.smul r x) (rm.neg (rm.smul r x)) := by
    rw [← rm.smul_add, RMod.add_neg, RMod.smul_zero, RMod.add_neg]
  exact RMod.add_left_cancel rm h

theorem RMod.neg_smul (r : R) (x : M) : rm.smul (cr.neg r) x = rm.neg (rm.smul r x) := by
  have h : rm.add (rm.smul r x) (rm.smul (cr.neg r) x) = rm.add (rm.smul r x) (rm.neg (rm.smul r x)) := by
    rw [← rm.add_smul, cr.add_neg, RMod.zero_smul, RMod.add_neg]
  exact RMod.add_left_cancel rm h

end RModLemmas

structure RLinMap {R : Type} {cr : CRing R} {M N : Type}
    (rm : RMod cr M) (rn : RMod cr N) where
  toFun : M → N
  map_add : ∀ x y, toFun (rm.add x y) = rn.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (rm.smul r x) = rn.smul r (toFun x)

theorem RLinMap.map_zero {R : Type} {cr : CRing R} {M N : Type}
    {rm : RMod cr M} {rn : RMod cr N} (f : RLinMap rm rn) :
    f.toFun rm.zero = rn.zero := by
  have h := f.map_smul cr.zero rm.zero
  rw [RMod.zero_smul, RMod.zero_smul] at h
  exact h

theorem RLinMap.map_neg {R : Type} {cr : CRing R} {M N : Type}
    {rm : RMod cr M} {rn : RMod cr N} (f : RLinMap rm rn) (x : M) :
    f.toFun (rm.neg x) = rn.neg (f.toFun x) := by
  have h : rn.add (f.toFun x) (f.toFun (rm.neg x)) = rn.add (f.toFun x) (rn.neg (f.toFun x)) := by
    rw [← f.map_add, RMod.add_neg, f.map_zero, RMod.add_neg]
  exact RMod.add_left_cancel rn h

def RLinMap.rmod {R : Type} {cr : CRing R} {M N : Type}
    (rm : RMod cr M) (rn : RMod cr N) : RMod cr (RLinMap rm rn) where
  zero := { toFun := fun _ => rn.zero, map_add := fun _ _ => (rn.zero_add _).symm, map_smul := fun r _ => (RMod.smul_zero rn r).symm }
  add f g :=
    { toFun := fun x => rn.add (f.toFun x) (g.toFun x)
      map_add := fun x y => by
        rw [f.map_add, g.map_add, rn.add_assoc, ← rn.add_assoc (f.toFun y), rn.add_comm (f.toFun y) (g.toFun x), rn.add_assoc, ← rn.add_assoc]
      map_smul := fun r x => by rw [f.map_smul, g.map_smul, rn.smul_add] }
  neg f :=
    { toFun := fun x => rn.neg (f.toFun x)
      map_add := fun x y => by
        rw [f.map_add]
        have h : rn.add (rn.add (f.toFun x) (f.toFun y)) (rn.add (rn.neg (f.toFun x)) (rn.neg (f.toFun y)))
               = rn.add (rn.add (f.toFun x) (f.toFun y)) (rn.neg (rn.add (f.toFun x) (f.toFun y))) := by
          rw [rn.add_assoc, ← rn.add_assoc (f.toFun y), rn.add_comm (f.toFun y) (rn.neg (f.toFun x)), rn.add_assoc, RMod.add_neg, RMod.add_zero, RMod.add_neg, RMod.add_neg]
        exact (RMod.add_left_cancel rn h).symm
      map_smul := fun r x => by rw [f.map_smul, RMod.smul_neg] }
  smul r f :=
    { toFun := fun x => rn.smul r (f.toFun x)
      map_add := fun x y => by rw [f.map_add, rn.smul_add]
      map_smul := fun s x => by rw [f.map_smul, ← rn.mul_smul, cr.mul_comm, rn.mul_smul] }
  add_assoc f g h := by
    have : ∀ x, rn.add (rn.add (f.toFun x) (g.toFun x)) (h.toFun x) = rn.add (f.toFun x) (rn.add (g.toFun x) (h.toFun x)) :=
      fun x => rn.add_assoc _ _ _
    cases f; cases g; cases h; simp; funext x; exact this x
  zero_add f := by
    cases f; simp; funext x; exact rn.zero_add _
  add_comm f g := by
    cases f; cases g; simp; funext x; exact rn.add_comm _ _
  neg_add f := by
    cases f; simp; funext x; exact rn.neg_add _
  smul_add r f g := by
    cases f; cases g; simp; funext x; exact rn.smul_add r _ _
  add_smul r s f := by
    cases f; simp; funext x; exact rn.add_smul r s _
  mul_smul r s f := by
    cases f; simp; funext x; exact rn.mul_smul r s _
  one_smul f := by
    cases f; simp; funext x; exact rn.one_smul _

def RLinMap.comp {R : Type} {cr : CRing R} {M N P : Type}
    {rm : RMod cr M} {rn : RMod cr N} {rp : RMod cr P}
    (g : RLinMap rn rp) (f : RLinMap rm rn) : RLinMap rm rp where
  toFun := fun x => g.toFun (f.toFun x)
  map_add := fun x y => by rw [f.map_add, g.map_add]
  map_smul := fun r x => by rw [f.map_smul, g.map_smul]

/-! ## 2. Universal R-Module Quotients (Expr + QuotMod) -/

inductive ModExpr (R : Type) (α : Type) : Type where
  | zero : ModExpr R α
  | of : α → ModExpr R α
  | add : ModExpr R α → ModExpr R α → ModExpr R α
  | neg : ModExpr R α → ModExpr R α
  | smul : R → ModExpr R α → ModExpr R α

inductive ModEqv {R : Type} (cr : CRing R) {α : Type}
    (rel : ModExpr R α → ModExpr R α → Prop) : ModExpr R α → ModExpr R α → Prop where
  | rel {x y} : rel x y → ModEqv cr rel x y
  | refl (x) : ModEqv cr rel x x
  | symm {x y} : ModEqv cr rel x y → ModEqv cr rel y x
  | trans {x y z} : ModEqv cr rel x y → ModEqv cr rel y z → ModEqv cr rel x z
  | add_congr {x₁ x₂ y₁ y₂} :
      ModEqv cr rel x₁ x₂ → ModEqv cr rel y₁ y₂ → ModEqv cr rel (.add x₁ y₁) (.add x₂ y₂)
  | neg_congr {x₁ x₂} : ModEqv cr rel x₁ x₂ → ModEqv cr rel (.neg x₁) (.neg x₂)
  | smul_congr (r : R) {x₁ x₂} : ModEqv cr rel x₁ x₂ → ModEqv cr rel (.smul r x₁) (.smul r x₂)
  | add_assoc (x y z) : ModEqv cr rel (.add (.add x y) z) (.add x (.add y z))
  | zero_add (x) : ModEqv cr rel (.add .zero x) x
  | add_comm (x y) : ModEqv cr rel (.add x y) (.add y x)
  | neg_add (x) : ModEqv cr rel (.add (.neg x) x) .zero
  | smul_add (r x y) : ModEqv cr rel (.smul r (.add x y)) (.add (.smul r x) (.smul r y))
  | add_smul (r s x) : ModEqv cr rel (.smul (cr.add r s) x) (.add (.smul r x) (.smul s x))
  | mul_smul (r s x) : ModEqv cr rel (.smul (cr.mul r s) x) (.smul r (.smul s x))
  | one_smul (x) : ModEqv cr rel (.smul cr.one x) x

abbrev QuotMod {R : Type} (cr : CRing R) (α : Type)
    (rel : ModExpr R α → ModExpr R α → Prop) : Type :=
  Quot (ModEqv cr rel)

namespace QuotMod
variable {R : Type} {cr : CRing R} {α : Type} {rel : ModExpr R α → ModExpr R α → Prop}

abbrev mk (x : ModExpr R α) : QuotMod cr α rel := Quot.mk _ x
def of (a : α) : QuotMod cr α rel := Quot.mk _ (.of a)
def zero : QuotMod cr α rel := Quot.mk _ .zero

def add : QuotMod cr α rel → QuotMod cr α rel → QuotMod cr α rel :=
  fun q₁ q₂ =>
    Quot.lift (fun x =>
      Quot.lift (fun y => mk (.add x y))
        (fun _ _ h => Quot.sound (ModEqv.add_congr (ModEqv.refl _) h)) q₂)
      (fun _ _ h => by
        induction q₂ using Quot.ind with
        | _ y => exact Quot.sound (ModEqv.add_congr h (ModEqv.refl _))) q₁

def neg : QuotMod cr α rel → QuotMod cr α rel :=
  Quot.lift (fun x => mk (.neg x))
    (fun _ _ h => Quot.sound (ModEqv.neg_congr h))

def smul (r : R) : QuotMod cr α rel → QuotMod cr α rel :=
  Quot.lift (fun x => mk (.smul r x))
    (fun _ _ h => Quot.sound (ModEqv.smul_congr r h))

def rmod : RMod cr (QuotMod cr α rel) where
  zero := zero
  add := add
  neg := neg
  smul := smul
  add_assoc := fun a b c => by
    induction a using Quot.ind; induction b using Quot.ind; induction c using Quot.ind
    exact Quot.sound (ModEqv.add_assoc _ _ _)
  zero_add := fun a => by
    induction a using Quot.ind; exact Quot.sound (ModEqv.zero_add _)
  add_comm := fun a b => by
    induction a using Quot.ind; induction b using Quot.ind; exact Quot.sound (ModEqv.add_comm _ _)
  neg_add := fun a => by
    induction a using Quot.ind; exact Quot.sound (ModEqv.neg_add _)
  smul_add := fun r a b => by
    induction a using Quot.ind; induction b using Quot.ind; exact Quot.sound (ModEqv.smul_add r _ _)
  add_smul := fun r s a => by
    induction a using Quot.ind; exact Quot.sound (ModEqv.add_smul r s _)
  mul_smul := fun r s a => by
    induction a using Quot.ind; exact Quot.sound (ModEqv.mul_smul r s _)
  one_smul := fun a => by
    induction a using Quot.ind; exact Quot.sound (ModEqv.one_smul _)

theorem sound {x y : ModExpr R α} (h : rel x y) :
    (mk x : QuotMod cr α rel) = mk y :=
  Quot.sound (ModEqv.rel h)

def evalExpr {M : Type} (rm : RMod cr M) (f : α → M) : ModExpr R α → M
  | .zero => rm.zero
  | .of a => f a
  | .add x y => rm.add (evalExpr rm f x) (evalExpr rm f y)
  | .neg x => rm.neg (evalExpr rm f x)
  | .smul r x => rm.smul r (evalExpr rm f x)

theorem evalExpr_respects {M : Type} (rm : RMod cr M) (f : α → M)
    (hrel : ∀ {x y}, rel x y → evalExpr rm f x = evalExpr rm f y)
    {x y : ModExpr R α} (h : ModEqv cr rel x y) :
    evalExpr rm f x = evalExpr rm f y := by
  induction h with
  | rel h => exact hrel h
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | add_congr _ _ ih1 ih2 => dsimp [evalExpr]; rw [ih1, ih2]
  | neg_congr _ ih => dsimp [evalExpr]; rw [ih]
  | smul_congr r _ ih => dsimp [evalExpr]; rw [ih]
  | add_assoc x y z => exact rm.add_assoc _ _ _
  | zero_add x => exact rm.zero_add _
  | add_comm x y => exact rm.add_comm _ _
  | neg_add x => exact rm.neg_add _
  | smul_add r x y => exact rm.smul_add r _ _
  | add_smul r s x => exact rm.add_smul r s _
  | mul_smul r s x => exact rm.mul_smul r s _
  | one_smul x => exact rm.one_smul _

def lift {M : Type} (rm : RMod cr M) (f : α → M)
    (hrel : ∀ {x y}, rel x y → evalExpr rm f x = evalExpr rm f y) :
    RLinMap (rmod (cr := cr) (α := α) (rel := rel)) rm where
  toFun := Quot.lift (evalExpr rm f) (fun _ _ h => evalExpr_respects rm f hrel h)
  map_add := fun a b => by
    induction a using Quot.ind; induction b using Quot.ind; rfl
  map_smul := fun r a => by
    induction a using Quot.ind; rfl

@[simp] theorem lift_of {M : Type} (rm : RMod cr M) (f : α → M)
    (hrel : ∀ {x y}, rel x y → evalExpr rm f x = evalExpr rm f y) (a : α) :
    (lift rm f hrel).toFun (of a) = f a := rfl

@[simp] theorem lift_mk {M : Type} (rm : RMod cr M) (f : α → M)
    (hrel : ∀ {x y}, rel x y → evalExpr rm f x = evalExpr rm f y) (x : ModExpr R α) :
    (lift rm f hrel).toFun (mk x) = evalExpr rm f x := rfl

theorem ext_of {M : Type} (rm : RMod cr M)
    {φ ψ : RLinMap (rmod (cr := cr) (α := α) (rel := rel)) rm}
    (h : ∀ a : α, φ.toFun (of a) = ψ.toFun (of a)) :
    ∀ x, φ.toFun x = ψ.toFun x := by
  intro x
  induction x using Quot.ind with
  | _ e =>
    induction e with
    | zero => exact φ.map_zero.trans ψ.map_zero.symm
    | of a => exact h a
    | add x y ihx ihy =>
      have ha : Quot.mk (ModEqv cr rel) (ModExpr.add x y) = (rmod (cr := cr) (α := α) (rel := rel)).add (mk x) (mk y) := rfl
      rw [ha, φ.map_add, ψ.map_add]
      exact congr (congrArg rm.add ihx) ihy
    | neg x ih =>
      have hn : Quot.mk (ModEqv cr rel) (ModExpr.neg x) = (rmod (cr := cr) (α := α) (rel := rel)).neg (mk x) := rfl
      rw [hn, φ.map_neg, ψ.map_neg]
      exact congrArg rm.neg ih
    | smul r x ih =>
      have hs : Quot.mk (ModEqv cr rel) (ModExpr.smul r x) = (rmod (cr := cr) (α := α) (rel := rel)).smul r (mk x) := rfl
      rw [hs, φ.map_smul, ψ.map_smul]
      exact congrArg (rm.smul r) ih

end QuotMod

/-! ## 3. Algebraic Diagram Spaces L(N', N) -/

inductive Gen : Nat → Nat → Type where
  | c (n j : Nat) (hj : j < n + 2) : Gen n (n + 2)
  | cdag (n j : Nat) (hj : j < n + 2) : Gen (n + 2) n

inductive Word : Nat → Nat → Type where
  | nil (N : Nat) : Word N N
  | cons {N M K : Nat} : Gen N M → Word M K → Word N K

def Word.append {N M K : Nat} : Word N M → Word M K → Word N K
  | .nil _, w₂ => w₂
  | .cons g w₁, w₂ => .cons g (Word.append w₁ w₂)

theorem Word.append_assoc {N M K P : Nat} (w₁ : Word N M) (w₂ : Word M K) (w₃ : Word K P) :
    Word.append (Word.append w₁ w₂) w₃ = Word.append w₁ (Word.append w₂ w₃) := by
  induction w₁ with
  | nil => rfl
  | cons g w ih => simp [Word.append, ih]

theorem Word.append_nil {N M : Nat} (w : Word N M) :
    Word.append w (.nil M) = w := by
  induction w with
  | nil => rfl
  | cons g w ih => simp [Word.append, ih]

def Word.single {N M : Nat} (g : Gen N M) : Word N M := .cons g (.nil M)

-- Convenience constructors for Word of length 2
def w2 {A B C : Nat} (g₁ : Gen A B) (g₂ : Gen B C) : Word A C :=
  .cons g₁ (.cons g₂ (.nil C))

def w4 {A B C D E : Nat} (g₁ : Gen A B) (g₂ : Gen B C) (g₃ : Gen C D) (g₄ : Gen D E) : Word A E :=
  .cons g₁ (.cons g₂ (.cons g₃ (.cons g₄ (.nil E))))

-- Exact relations (2.5a)-(2.5i) of Ikhlef & Morin-Duchesne (arXiv:2509.11756)
-- Indexed by input/output sizes using n so n+2 >= 2 automatically!
inductive BaseLRel {R : Type} (cr : CRing R) (β : R) :
    {N N' : Nat} → ModExpr R (Word N N') → ModExpr R (Word N N') → Prop where
  -- (2.5a) j <= k - 2: c_{n+2, j} c_{n+4, k} = c_{n+2, k-2} c_{n+4, j}
  -- Here j >= 1, k >= j+2, k <= n+3
  | rel_25a_le (n j k : Nat) (hj1 : 1 ≤ j) (hjk : j + 2 ≤ k) (hk : k ≤ n + 3) :
      BaseLRel cr β
        (.of (w2 (.c n j (by omega)) (.c (n + 2) k (by omega))))
        (.of (w2 (.c n (k - 2) (by omega)) (.c (n + 2) j (by omega))))
  -- (2.5a) j >= k: c_{n+2, j} c_{n+4, k} = c_{n+2, k} c_{n+4, j+2}
  | rel_25a_ge (n j k : Nat) (hk1 : 1 ≤ k) (hkj : k ≤ j) (hj : j ≤ n + 1) :
      BaseLRel cr β
        (.of (w2 (.c n j (by omega)) (.c (n + 2) k (by omega))))
        (.of (w2 (.c n k (by omega)) (.c (n + 2) (j + 2) (by omega))))
  -- (2.5b) j <= k: cdag_{n+4, j} cdag_{n+2, k} = cdag_{n+4, k+2} cdag_{n+2, j}
  | rel_25b_le (n j k : Nat) (hj1 : 1 ≤ j) (hjk : j ≤ k) (hk : k ≤ n + 1) :
      BaseLRel cr β
        (.of (w2 (.cdag (n + 2) j (by omega)) (.cdag n k (by omega))))
        (.of (w2 (.cdag (n + 2) (k + 2) (by omega)) (.cdag n j (by omega))))
  -- (2.5b) j >= k + 2: cdag_{n+4, j} cdag_{n+2, k} = cdag_{n+4, k} cdag_{n+2, j-2}
  | rel_25b_ge (n j k : Nat) (hk1 : 1 ≤ k) (hkj : k + 2 ≤ j) (hj : j ≤ n + 3) :
      BaseLRel cr β
        (.of (w2 (.cdag (n + 2) j (by omega)) (.cdag n k (by omega))))
        (.of (w2 (.cdag (n + 2) k (by omega)) (.cdag n (j - 2) (by omega))))
  -- (2.5c) j <= k - 1: cdag_{n+2, j} c_{n+2, k} = c_{n+4, k+2} cdag_{n+4, j}
  | rel_25c_lt (n j k : Nat) (hj1 : 1 ≤ j) (hjk : j + 1 ≤ k) (hk : k ≤ n + 1) :
      BaseLRel cr β
        (.of (w2 (.cdag n j (by omega)) (.c n k (by omega))))
        (.of (w2 (.c (n + 2) (k + 2) (by omega)) (.cdag (n + 2) j (by omega))))
  -- (2.5c) j = k: cdag_{n+2, j} c_{n+2, j} = c_{n+4, j} cdag_{n+4, j+2}
  | rel_25c_eq1 (n j : Nat) (hj1 : 1 ≤ j) (hj : j ≤ n + 1) :
      BaseLRel cr β
        (.of (w2 (.cdag n j (by omega)) (.c n j (by omega))))
        (.of (w2 (.c (n + 2) j (by omega)) (.cdag (n + 2) (j + 2) (by omega))))
  -- (2.5c) j = k: cdag_{n+2, j} c_{n+2, j} = c_{n+4, j+2} cdag_{n+4, j}
  | rel_25c_eq2 (n j : Nat) (hj1 : 1 ≤ j) (hj : j ≤ n + 1) :
      BaseLRel cr β
        (.of (w2 (.cdag n j (by omega)) (.c n j (by omega))))
        (.of (w2 (.c (n + 2) (j + 2) (by omega)) (.cdag (n + 2) j (by omega))))
  -- (2.5c) j >= k + 1: cdag_{n+2, j} c_{n+2, k} = c_{n+4, k} cdag_{n+4, j+2}
  | rel_25c_gt (n j k : Nat) (hk1 : 1 ≤ k) (hkj : k + 1 ≤ j) (hj : j ≤ n + 1) :
      BaseLRel cr β
        (.of (w2 (.cdag n j (by omega)) (.c n k (by omega))))
        (.of (w2 (.c (n + 2) k (by omega)) (.cdag (n + 2) (j + 2) (by omega))))
  -- (2.5d) j <= k - 2: c_{n+4, j} cdag_{n+4, k} = cdag_{n+2, k-2} c_{n+2, j}
  | rel_25d_le (n j k : Nat) (hj1 : 1 ≤ j) (hjk : j + 2 ≤ k) (hk : k ≤ n + 3) :
      BaseLRel cr β
        (.of (w2 (.c (n + 2) j (by omega)) (.cdag (n + 2) k (by omega))))
        (.of (w2 (.cdag n (k - 2) (by omega)) (.c n j (by omega))))
  -- (2.5d) j = k - 1: c_{n+2, j} cdag_{n+2, j+1} = id_n
  | rel_25d_adj1 (n j : Nat) (hj1 : 1 ≤ j) (hj : j ≤ n) :
      BaseLRel cr β
        (.of (w2 (.c n j (by omega)) (.cdag n (j + 1) (by omega))))
        (.of (.nil n))
  -- (2.5d) j = k + 1: c_{n+2, j+1} cdag_{n+2, j} = id_n
  | rel_25d_adj2 (n j : Nat) (hj1 : 1 ≤ j) (hj : j ≤ n) :
      BaseLRel cr β
        (.of (w2 (.c n (j + 1) (by omega)) (.cdag n j (by omega))))
        (.of (.nil n))
  -- (2.5d) j = k: c_{n+2, j} cdag_{n+2, j} = beta * id_n
  | rel_25d_eq (n j : Nat) (hj1 : 1 ≤ j) (hj : j ≤ n + 1) :
      BaseLRel cr β
        (.of (w2 (.c n j (by omega)) (.cdag n j (by omega))))
        (.smul β (.of (.nil n)))
  -- (2.5d) j >= k + 2: c_{n+4, j} cdag_{n+4, k} = cdag_{n+2, k} c_{n+2, j-2}
  | rel_25d_ge (n j k : Nat) (hk1 : 1 ≤ k) (hkj : k + 2 ≤ j) (hj : j ≤ n + 3) :
      BaseLRel cr β
        (.of (w2 (.c (n + 2) j (by omega)) (.cdag (n + 2) k (by omega))))
        (.of (w2 (.cdag n k (by omega)) (.c n (j - 2) (by omega))))
  -- (2.5e): c_{n+2, 0} c_{n+4, j} = c_{n+2, j-1} c_{n+4, 0}, 2 <= j <= n+2
  | rel_25e (n j : Nat) (hj2 : 2 ≤ j) (hj : j ≤ n + 2) :
      BaseLRel cr β
        (.of (w2 (.c n 0 (by omega)) (.c (n + 2) j (by omega))))
        (.of (w2 (.c n (j - 1) (by omega)) (.c (n + 2) 0 (by omega))))
  -- (2.5f): cdag_{n+4, 0} cdag_{n+2, j} = cdag_{n+4, j+1} cdag_{n+2, 0}, 1 <= j <= n+1
  | rel_25f (n j : Nat) (hj1 : 1 ≤ j) (hj : j ≤ n + 1) :
      BaseLRel cr β
        (.of (w2 (.cdag (n + 2) 0 (by omega)) (.cdag n j (by omega))))
        (.of (w2 (.cdag (n + 2) (j + 1) (by omega)) (.cdag n 0 (by omega))))
  -- (2.5g): cdag_{n+2, 0} c_{n+2, j} = c_{n+4, j+1} cdag_{n+4, 0}, 1 <= j <= n+1
  | rel_25g (n j : Nat) (hj1 : 1 ≤ j) (hj : j ≤ n + 1) :
      BaseLRel cr β
        (.of (w2 (.cdag n 0 (by omega)) (.c n j (by omega))))
        (.of (w2 (.c (n + 2) (j + 1) (by omega)) (.cdag (n + 2) 0 (by omega))))
  -- (2.5h) j = 0: c_{n+2, 0} cdag_{n+2, 0} = beta * id_n
  | rel_25h_0 (n : Nat) :
      BaseLRel cr β
        (.of (w2 (.c n 0 (by omega)) (.cdag n 0 (by omega))))
        (.smul β (.of (.nil n)))
  -- (2.5h) j = 1: c_{n+2, 0} cdag_{n+2, 1} = c_{n+2, n+1} cdag_{n+2, 0}
  | rel_25h_1 (n : Nat) :
      BaseLRel cr β
        (.of (w2 (.c n 0 (by omega)) (.cdag n 1 (by omega))))
        (.of (w2 (.c n (n + 1) (by omega)) (.cdag n 0 (by omega))))
  -- (2.5h) 2 <= j <= n+2 (here n_in = n + 2, so output is n, N = n + 4):
  | rel_25h_mid (n j : Nat) (hj2 : 2 ≤ j) (hj : j ≤ n + 2) :
      BaseLRel cr β
        (.of (w2 (.c (n + 2) 0 (by omega)) (.cdag (n + 2) j (by omega))))
        (.of (w2 (.cdag n (j - 1) (by omega)) (.c n 0 (by omega))))
  -- (2.5h) j = n + 1: c_{n+2, 0} cdag_{n+2, n+1} = c_{n+2, 1} cdag_{n+2, 0}
  | rel_25h_last (n : Nat) :
      BaseLRel cr β
        (.of (w2 (.c n 0 (by omega)) (.cdag n (n + 1) (by omega))))
        (.of (w2 (.c n 1 (by omega)) (.cdag n 0 (by omega))))
  -- (2.5i) for n >= 1 (i.e. N = n + 2 >= 3):
  | rel_25i_1 (n : Nat) (hn : 1 ≤ n) :
      BaseLRel cr β
        (.of (w4 (.c n 1 (by omega)) (.cdag n 0 (by omega)) (.c n 0 (by omega)) (.cdag n 1 (by omega))))
        (.of (.nil n))
  | rel_25i_2 (n : Nat) (hn : 1 ≤ n) :
      BaseLRel cr β
        (.of (w4 (.c n 0 (by omega)) (.cdag n 1 (by omega)) (.c n 1 (by omega)) (.cdag n 0 (by omega))))
        (.of (.nil n))

-- Context closure in Word for LRel
def exprWrapWord {R : Type} {N A B N' : Nat} (w₁ : Word N A) (w₂ : Word B N') :
    ModExpr R (Word A B) → ModExpr R (Word N N')
  | .zero => .zero
  | .of w => .of (Word.append w₁ (Word.append w w₂))
  | .add x y => .add (exprWrapWord w₁ w₂ x) (exprWrapWord w₁ w₂ y)
  | .neg x => .neg (exprWrapWord w₁ w₂ x)
  | .smul r x => .smul r (exprWrapWord w₁ w₂ x)

inductive LRel {R : Type} (cr : CRing R) (β : R) (N N' : Nat) :
    ModExpr R (Word N N') → ModExpr R (Word N N') → Prop where
  | ctx {A B : Nat} (w₁ : Word N A) (w₂ : Word B N') {x y : ModExpr R (Word A B)} :
      BaseLRel cr β x y → LRel cr β N N' (exprWrapWord w₁ w₂ x) (exprWrapWord w₁ w₂ y)

abbrev L {R : Type} (cr : CRing R) (β : R) (N N' : Nat) : Type :=
  QuotMod cr (Word N N') (LRel cr β N N')

namespace L
variable {R : Type} {cr : CRing R} {β : R}

abbrev rmod (N N' : Nat) : RMod cr (L cr β N N') := QuotMod.rmod
abbrev ofWord {N N' : Nat} (w : Word N N') : L cr β N N' := QuotMod.of w
def ofGen {N N' : Nat} (g : Gen N N') : L cr β N N' := ofWord (Word.single g)
def id (N : Nat) : L cr β N N := ofWord (.nil N)

def c (n j : Nat) (hj : j < n + 2) : L cr β n (n + 2) := ofGen (.c n j hj)
def cdag (n j : Nat) (hj : j < n + 2) : L cr β (n + 2) n := ofGen (.cdag n j hj)

-- Composition on L: first lift right argument for fixed left Word, then lift left argument!
private def compWordRight {N M K : Nat} (w₁ : Word N M) :
    RLinMap (rmod (cr := cr) (β := β) M K) (rmod (cr := cr) (β := β) N K) :=
  QuotMod.lift (rmod N K) (fun w₂ => ofWord (Word.append w₁ w₂)) (by
    intro x y hrel
    cases hrel with
    | @ctx A B u₁ u₂ x' y' hb =>
      -- exprWrapWord u₁ u₂ inside w₁ gives exprWrapWord (w₁ ++ u₁) u₂
      have heq : ∀ e : ModExpr R (Word A B),
          QuotMod.evalExpr (rmod (cr := cr) (β := β) N K) (fun w₂ => ofWord (Word.append w₁ w₂)) (exprWrapWord u₁ u₂ e)
          = QuotMod.mk (exprWrapWord (Word.append w₁ u₁) u₂ e) := by
        intro e
        induction e with
        | zero => rfl
        | of w =>
          change QuotMod.of (Word.append w₁ (Word.append u₁ (Word.append w u₂))) =
                 QuotMod.of (Word.append (Word.append w₁ u₁) (Word.append w u₂))
          rw [Word.append_assoc]
        | add a b iha ihb => dsimp [exprWrapWord, QuotMod.evalExpr] at *; rw [iha, ihb]; rfl
        | neg a iha => dsimp [exprWrapWord, QuotMod.evalExpr] at *; rw [iha]; rfl
        | smul r a iha => dsimp [exprWrapWord, QuotMod.evalExpr] at *; rw [iha]; rfl
      rw [heq x', heq y']
      exact QuotMod.sound (LRel.ctx (Word.append w₁ u₁) u₂ hb))

private def compWordLeft {N M K : Nat} (w₂ : Word M K) :
    RLinMap (rmod (cr := cr) (β := β) N M) (rmod (cr := cr) (β := β) N K) :=
  QuotMod.lift (rmod N K) (fun w₁ => ofWord (Word.append w₁ w₂)) (by
    intro x y hrel
    cases hrel with
    | @ctx A B u₁ u₂ x' y' hb =>
      have heq : ∀ e : ModExpr R (Word A B),
          QuotMod.evalExpr (rmod (cr := cr) (β := β) N K) (fun w₁ => ofWord (Word.append w₁ w₂)) (exprWrapWord u₁ u₂ e)
          = QuotMod.mk (exprWrapWord u₁ (Word.append u₂ w₂) e) := by
        intro e
        induction e with
        | zero => rfl
        | of w =>
          change QuotMod.of (Word.append (Word.append u₁ (Word.append w u₂)) w₂) =
                 QuotMod.of (Word.append u₁ (Word.append w (Word.append u₂ w₂)))
          rw [Word.append_assoc, Word.append_assoc]
        | add a b iha ihb => dsimp [exprWrapWord, QuotMod.evalExpr] at *; rw [iha, ihb]; rfl
        | neg a iha => dsimp [exprWrapWord, QuotMod.evalExpr] at *; rw [iha]; rfl
        | smul r a iha => dsimp [exprWrapWord, QuotMod.evalExpr] at *; rw [iha]; rfl
      rw [heq x', heq y']
      exact QuotMod.sound (LRel.ctx u₁ (Word.append u₂ w₂) hb))

def compMap {N M K : Nat} :
    RLinMap (rmod (cr := cr) (β := β) M K)
      (RLinMap.rmod (rmod (cr := cr) (β := β) N M) (rmod (cr := cr) (β := β) N K)) :=
  QuotMod.lift (RLinMap.rmod (rmod (cr := cr) (β := β) N M) (rmod (cr := cr) (β := β) N K))
    (fun w₂ => compWordLeft w₂) (by
    intro e₁ e₂ hrel
    have hpt : ∀ (w₁ : Word N M),
        (QuotMod.evalExpr (RLinMap.rmod (rmod (cr := cr) (β := β) N M) (rmod (cr := cr) (β := β) N K)) (fun w₂ => compWordLeft w₂) e₁).toFun (ofWord w₁)
      = (QuotMod.evalExpr (RLinMap.rmod (rmod (cr := cr) (β := β) N M) (rmod (cr := cr) (β := β) N K)) (fun w₂ => compWordLeft w₂) e₂).toFun (ofWord w₁) := by
      intro w₁
      have hev : ∀ e : ModExpr R (Word M K),
          (QuotMod.evalExpr (RLinMap.rmod (rmod (cr := cr) (β := β) N M) (rmod (cr := cr) (β := β) N K)) (fun w₂ => compWordLeft w₂) e).toFun (ofWord w₁)
          = (compWordRight w₁).toFun (QuotMod.mk e) := by
        intro e
        induction e with
        | zero => rfl
        | of w₂ => rfl
        | add a b iha ihb =>
          change (rmod N K).add _ _ = (compWordRight w₁).toFun ((rmod M K).add (QuotMod.mk a) (QuotMod.mk b))
          rw [(compWordRight w₁).map_add, iha, ihb]
        | neg a iha =>
          change (rmod N K).neg _ = (compWordRight w₁).toFun ((rmod M K).neg (QuotMod.mk a))
          rw [(compWordRight w₁).map_neg, iha]
        | smul r a iha =>
          change (rmod N K).smul r _ = (compWordRight w₁).toFun ((rmod M K).smul r (QuotMod.mk a))
          rw [(compWordRight w₁).map_smul, iha]
      rw [hev e₁, hev e₂, QuotMod.sound hrel]
    have hpt_all : ∀ x : L cr β N M,
        (QuotMod.evalExpr (RLinMap.rmod (rmod (cr := cr) (β := β) N M) (rmod (cr := cr) (β := β) N K)) (fun w₂ => compWordLeft w₂) e₁).toFun x
      = (QuotMod.evalExpr (RLinMap.rmod (rmod (cr := cr) (β := β) N M) (rmod (cr := cr) (β := β) N K)) (fun w₂ => compWordLeft w₂) e₂).toFun x :=
      QuotMod.ext_of (rmod N K) hpt
    cases h1 : QuotMod.evalExpr (RLinMap.rmod (rmod (cr := cr) (β := β) N M) (rmod (cr := cr) (β := β) N K)) (fun w₂ => compWordLeft w₂) e₁
    cases h2 : QuotMod.evalExpr (RLinMap.rmod (rmod (cr := cr) (β := β) N M) (rmod (cr := cr) (β := β) N K)) (fun w₂ => compWordLeft w₂) e₂
    simp
    funext x
    have := hpt_all x
    rw [h1, h2] at this
    exact this)

def comp {N M K : Nat} (x : L cr β N M) (y : L cr β M K) : L cr β N K :=
  ((compMap (cr := cr) (β := β)).toFun y).toFun x

theorem comp_ofWord {N M K : Nat} (w₁ : Word N M) (w₂ : Word M K) :
    comp (cr := cr) (β := β) (ofWord w₁) (ofWord w₂) = ofWord (Word.append w₁ w₂) := rfl

theorem comp_add_left {N M K : Nat} (x₁ x₂ : L cr β N M) (y : L cr β M K) :
    comp (cr := cr) (β := β) ((rmod N M).add x₁ x₂) y =
    (rmod N K).add (comp x₁ y) (comp x₂ y) :=
  ((compMap (cr := cr) (β := β)).toFun y).map_add x₁ x₂

theorem comp_smul_left {N M K : Nat} (r : R) (x : L cr β N M) (y : L cr β M K) :
    comp (cr := cr) (β := β) ((rmod N M).smul r x) y =
    (rmod N K).smul r (comp x y) :=
  ((compMap (cr := cr) (β := β)).toFun y).map_smul r x

theorem comp_zero_left {N M K : Nat} (y : L cr β M K) :
    comp (cr := cr) (β := β) (rmod N M).zero y = (rmod N K).zero :=
  ((compMap (cr := cr) (β := β)).toFun y).map_zero

theorem comp_add_right {N M K : Nat} (x : L cr β N M) (y₁ y₂ : L cr β M K) :
    comp (cr := cr) (β := β) x ((rmod M K).add y₁ y₂) =
    (rmod N K).add (comp x y₁) (comp x y₂) := by
  change (((compMap (cr := cr) (β := β)).toFun ((rmod M K).add y₁ y₂)).toFun x) = _
  rw [(compMap (cr := cr) (β := β)).map_add]
  rfl

theorem comp_smul_right {N M K : Nat} (r : R) (x : L cr β N M) (y : L cr β M K) :
    comp (cr := cr) (β := β) x ((rmod M K).smul r y) =
    (rmod N K).smul r (comp x y) := by
  change (((compMap (cr := cr) (β := β)).toFun ((rmod M K).smul r y)).toFun x) = _
  rw [(compMap (cr := cr) (β := β)).map_smul]
  rfl

theorem comp_zero_right {N M K : Nat} (x : L cr β N M) :
    comp (cr := cr) (β := β) x (rmod M K).zero = (rmod N K).zero := by
  change (((compMap (cr := cr) (β := β)).toFun (rmod M K).zero).toFun x) = _
  rw [(compMap (cr := cr) (β := β)).map_zero]
  rfl

theorem comp_assoc {N M K P : Nat} (x : L cr β N M) (y : L cr β M K) (z : L cr β K P) :
    comp (cr := cr) (β := β) (comp x y) z = comp x (comp y z) := by
  have hz : ∀ w₃ : Word K P, comp (cr := cr) (β := β) (comp x y) (ofWord w₃) = comp x (comp y (ofWord w₃)) := by
    intro w₃
    have hy : ∀ w₂ : Word M K, comp (cr := cr) (β := β) (comp x (ofWord w₂)) (ofWord w₃) = comp x (comp (ofWord w₂) (ofWord w₃)) := by
      intro w₂
      have hx : ∀ w₁ : Word N M, comp (cr := cr) (β := β) (comp (ofWord w₁) (ofWord w₂)) (ofWord w₃) = comp (ofWord w₁) (comp (ofWord w₂) (ofWord w₃)) := by
        intro w₁
        simp only [comp_ofWord, Word.append_assoc]
      exact QuotMod.ext_of (rmod N P) (φ := {
        toFun := fun a => comp (comp a (ofWord w₂)) (ofWord w₃)
        map_add := fun a b => by rw [comp_add_left, comp_add_left]
        map_smul := fun r a => by rw [comp_smul_left, comp_smul_left]
      }) (ψ := {
        toFun := fun a => comp a (comp (ofWord w₂) (ofWord w₃))
        map_add := fun a b => by rw [comp_add_left]
        map_smul := fun r a => by rw [comp_smul_left]
      }) hx x
    exact QuotMod.ext_of (rmod N P) (φ := {
      toFun := fun b => comp (comp x b) (ofWord w₃)
      map_add := fun a b => by rw [comp_add_right, comp_add_left]
      map_smul := fun r a => by rw [comp_smul_right, comp_smul_left]
    }) (ψ := {
      toFun := fun b => comp x (comp b (ofWord w₃))
      map_add := fun a b => by rw [comp_add_left, comp_add_right]
      map_smul := fun r a => by rw [comp_smul_left, comp_smul_right]
    }) hy y
  exact QuotMod.ext_of (rmod N P) (φ := {
    toFun := fun c => comp (comp x y) c
    map_add := fun a b => comp_add_right (comp x y) a b
    map_smul := fun r a => comp_smul_right r (comp x y) a
  }) (ψ := {
    toFun := fun c => comp x (comp y c)
    map_add := fun a b => by rw [comp_add_right, comp_add_right]
    map_smul := fun r a => by rw [comp_smul_right, comp_smul_right]
  }) hz z

theorem id_comp {N M : Nat} (x : L cr β N M) :
    comp (cr := cr) (β := β) (id N) x = x := by
  exact QuotMod.ext_of (rmod N M) (φ := {
    toFun := fun y => comp (id N) y
    map_add := comp_add_right (id N)
    map_smul := fun r y => comp_smul_right r (id N) y
  }) (ψ := {
    toFun := fun y => y
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
  }) (fun _ => rfl) x

theorem comp_id {N M : Nat} (x : L cr β N M) :
    comp (cr := cr) (β := β) x (id M) = x := by
  exact QuotMod.ext_of (rmod N M) (φ := {
    toFun := fun y => comp y (id M)
    map_add := fun a b => comp_add_left a b (id M)
    map_smul := fun r a => comp_smul_left r a (id M)
  }) (ψ := {
    toFun := fun y => y
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
  }) (fun w => by simp [id, comp_ofWord, Word.append_nil]) x

private theorem exprWrapWord_nil {A B : Nat} (e : ModExpr R (Word A B)) :
    exprWrapWord (.nil A) (.nil B) e = e := by
  induction e with
  | zero => rfl
  | of w => simp [exprWrapWord, Word.append, Word.append_nil]
  | add a b iha ihb => simp [exprWrapWord, iha, ihb]
  | neg a iha => simp [exprWrapWord, iha]
  | smul r a iha => simp [exprWrapWord, iha]

private theorem base_eq {A B : Nat} {x y : ModExpr R (Word A B)} (h : BaseLRel cr β x y) :
    (QuotMod.mk x : L cr β A B) = QuotMod.mk y := by
  rw [← exprWrapWord_nil x, ← exprWrapWord_nil y]
  exact QuotMod.sound (LRel.ctx (.nil A) (.nil B) h)

-- Omega and Omega_inv for all N >= 0 (at N=0, both equal f = c_{2,1} c^dag_{2,0})
def om (N : Nat) : L cr β N N :=
  comp (c N 1 (by omega)) (cdag N 0 (by omega))

def omInv (N : Nat) : L cr β N N :=
  comp (c N 0 (by omega)) (cdag N 1 (by omega))

-- Lifted relation lemmas
theorem c_c_le (n j k : Nat) (hj1 : 1 ≤ j) (hjk : j + 2 ≤ k) (hk : k ≤ n + 3) :
    comp (c (cr := cr) (β := β) n j (by omega)) (c (n + 2) k (by omega)) =
    comp (c n (k - 2) (by omega)) (c (n + 2) j (by omega)) :=
  base_eq (.rel_25a_le n j k hj1 hjk hk)

theorem c_c_ge (n j k : Nat) (hk1 : 1 ≤ k) (hkj : k ≤ j) (hj : j ≤ n + 1) :
    comp (c (cr := cr) (β := β) n j (by omega)) (c (n + 2) k (by omega)) =
    comp (c n k (by omega)) (c (n + 2) (j + 2) (by omega)) :=
  base_eq (.rel_25a_ge n j k hk1 hkj hj)

theorem cdag_cdag_le (n j k : Nat) (hj1 : 1 ≤ j) (hjk : j ≤ k) (hk : k ≤ n + 1) :
    comp (cdag (cr := cr) (β := β) (n + 2) j (by omega)) (cdag n k (by omega)) =
    comp (cdag (n + 2) (k + 2) (by omega)) (cdag n j (by omega)) :=
  base_eq (.rel_25b_le n j k hj1 hjk hk)

theorem cdag_cdag_ge (n j k : Nat) (hk1 : 1 ≤ k) (hkj : k + 2 ≤ j) (hj : j ≤ n + 3) :
    comp (cdag (cr := cr) (β := β) (n + 2) j (by omega)) (cdag n k (by omega)) =
    comp (cdag (n + 2) k (by omega)) (cdag n (j - 2) (by omega)) :=
  base_eq (.rel_25b_ge n j k hk1 hkj hj)

theorem cdag_c_lt (n j k : Nat) (hj1 : 1 ≤ j) (hjk : j + 1 ≤ k) (hk : k ≤ n + 1) :
    comp (cdag (cr := cr) (β := β) n j (by omega)) (c n k (by omega)) =
    comp (c (n + 2) (k + 2) (by omega)) (cdag (n + 2) j (by omega)) :=
  base_eq (.rel_25c_lt n j k hj1 hjk hk)

theorem cdag_c_eq1 (n j : Nat) (hj1 : 1 ≤ j) (hj : j ≤ n + 1) :
    comp (cdag (cr := cr) (β := β) n j (by omega)) (c n j (by omega)) =
    comp (c (n + 2) j (by omega)) (cdag (n + 2) (j + 2) (by omega)) :=
  base_eq (.rel_25c_eq1 n j hj1 hj)

theorem cdag_c_eq2 (n j : Nat) (hj1 : 1 ≤ j) (hj : j ≤ n + 1) :
    comp (cdag (cr := cr) (β := β) n j (by omega)) (c n j (by omega)) =
    comp (c (n + 2) (j + 2) (by omega)) (cdag (n + 2) j (by omega)) :=
  base_eq (.rel_25c_eq2 n j hj1 hj)

theorem cdag_c_gt (n j k : Nat) (hk1 : 1 ≤ k) (hkj : k + 1 ≤ j) (hj : j ≤ n + 1) :
    comp (cdag (cr := cr) (β := β) n j (by omega)) (c n k (by omega)) =
    comp (c (n + 2) k (by omega)) (cdag (n + 2) (j + 2) (by omega)) :=
  base_eq (.rel_25c_gt n j k hk1 hkj hj)

theorem c_cdag_le (n j k : Nat) (hj1 : 1 ≤ j) (hjk : j + 2 ≤ k) (hk : k ≤ n + 3) :
    comp (c (cr := cr) (β := β) (n + 2) j (by omega)) (cdag (n + 2) k (by omega)) =
    comp (cdag n (k - 2) (by omega)) (c n j (by omega)) :=
  base_eq (.rel_25d_le n j k hj1 hjk hk)

theorem c_cdag_adj1 (n j : Nat) (hj1 : 1 ≤ j) (hj : j ≤ n) :
    comp (c (cr := cr) (β := β) n j (by omega)) (cdag n (j + 1) (by omega)) = id n :=
  base_eq (.rel_25d_adj1 n j hj1 hj)

theorem c_cdag_adj2 (n j : Nat) (hj1 : 1 ≤ j) (hj : j ≤ n) :
    comp (c (cr := cr) (β := β) n (j + 1) (by omega)) (cdag n j (by omega)) = id n :=
  base_eq (.rel_25d_adj2 n j hj1 hj)

theorem c_cdag_eq (n j : Nat) (hj1 : 1 ≤ j) (hj : j ≤ n + 1) :
    comp (c (cr := cr) (β := β) n j (by omega)) (cdag n j (by omega)) =
    (rmod n n).smul β (id n) :=
  base_eq (.rel_25d_eq n j hj1 hj)

theorem c_cdag_ge (n j k : Nat) (hk1 : 1 ≤ k) (hkj : k + 2 ≤ j) (hj : j ≤ n + 3) :
    comp (c (cr := cr) (β := β) (n + 2) j (by omega)) (cdag (n + 2) k (by omega)) =
    comp (cdag n k (by omega)) (c n (j - 2) (by omega)) :=
  base_eq (.rel_25d_ge n j k hk1 hkj hj)

theorem c0_c (n j : Nat) (hj2 : 2 ≤ j) (hj : j ≤ n + 2) :
    comp (c (cr := cr) (β := β) n 0 (by omega)) (c (n + 2) j (by omega)) =
    comp (c n (j - 1) (by omega)) (c (n + 2) 0 (by omega)) :=
  base_eq (.rel_25e n j hj2 hj)

theorem cdag0_cdag (n j : Nat) (hj1 : 1 ≤ j) (hj : j ≤ n + 1) :
    comp (cdag (cr := cr) (β := β) (n + 2) 0 (by omega)) (cdag n j (by omega)) =
    comp (cdag (n + 2) (j + 1) (by omega)) (cdag n 0 (by omega)) :=
  base_eq (.rel_25f n j hj1 hj)

theorem cdag0_c (n j : Nat) (hj1 : 1 ≤ j) (hj : j ≤ n + 1) :
    comp (cdag (cr := cr) (β := β) n 0 (by omega)) (c n j (by omega)) =
    comp (c (n + 2) (j + 1) (by omega)) (cdag (n + 2) 0 (by omega)) :=
  base_eq (.rel_25g n j hj1 hj)

theorem c0_cdag0 (n : Nat) :
    comp (c (cr := cr) (β := β) n 0 (by omega)) (cdag n 0 (by omega)) =
    (rmod n n).smul β (id n) :=
  base_eq (.rel_25h_0 n)

theorem c0_cdag1 (n : Nat) :
    comp (c (cr := cr) (β := β) n 0 (by omega)) (cdag n 1 (by omega)) =
    comp (c n (n + 1) (by omega)) (cdag n 0 (by omega)) :=
  base_eq (.rel_25h_1 n)

theorem c0_cdag_mid (n j : Nat) (hj2 : 2 ≤ j) (hj : j ≤ n + 2) :
    comp (c (cr := cr) (β := β) (n + 2) 0 (by omega)) (cdag (n + 2) j (by omega)) =
    comp (cdag n (j - 1) (by omega)) (c n 0 (by omega)) :=
  base_eq (.rel_25h_mid n j hj2 hj)

theorem c0_cdag_last (n : Nat) :
    comp (c (cr := cr) (β := β) n 0 (by omega)) (cdag n (n + 1) (by omega)) =
    comp (c n 1 (by omega)) (cdag n 0 (by omega)) :=
  base_eq (.rel_25h_last n)

theorem om_omInv (n : Nat) (hn : 1 ≤ n) :
    comp (om (cr := cr) (β := β) n) (omInv n) = id n := by
  unfold om omInv
  rw [comp_assoc, ← comp_assoc (cdag n 0 _)]
  exact base_eq (.rel_25i_1 n hn)

theorem omInv_om (n : Nat) (hn : 1 ≤ n) :
    comp (omInv (cr := cr) (β := β) n) (om n) = id n := by
  unfold om omInv
  rw [comp_assoc, ← comp_assoc (cdag n 1 _)]
  exact base_eq (.rel_25i_2 n hn)

theorem om_eq_c0_cdag_last (n : Nat) :
    om (cr := cr) (β := β) n = comp (c n 0 (by omega)) (cdag n (n + 1) (by omega)) :=
  (c0_cdag_last n).symm

theorem omInv_eq_c_last_cdag0 (n : Nat) :
    omInv (cr := cr) (β := β) n = comp (c n (n + 1) (by omega)) (cdag n 0 (by omega)) :=
  c0_cdag1 n

theorem c1_omInv (n : Nat) :
    comp (c (cr := cr) (β := β) n 1 (by omega)) (omInv (n + 2)) = c n 0 (by omega) := by
  unfold omInv
  rw [← comp_assoc, ← c0_c n 2 (by omega) (by omega), comp_assoc]
  rw [c_cdag_adj2 (n + 2) 1 (by omega) (by omega), comp_id]

theorem c0_om (n : Nat) :
    comp (c (cr := cr) (β := β) n 0 (by omega)) (om (n + 2)) = c n 1 (by omega) := by
  rw [← c1_omInv n, comp_assoc, omInv_om (n + 2) (by omega), comp_id]

theorem c_last_om (n : Nat) :
    comp (c (cr := cr) (β := β) n (n + 1) (by omega)) (om (n + 2)) = c n 0 (by omega) := by
  have h1 : comp (c (cr := cr) (β := β) n (n + 1) (by omega)) (c (n + 2) 0 (by omega)) =
            comp (c n 0 (by omega)) (c (n + 2) (n + 2) (by omega)) := by
    have h := (c0_c (cr := cr) (β := β) n (n + 2) (by omega) (by omega)).symm
    simpa using h
  rw [om_eq_c0_cdag_last, ← comp_assoc, h1, comp_assoc]
  rw [c_cdag_adj1 (n + 2) (n + 2) (by omega) (by omega), comp_id]

theorem c0_omInv (n : Nat) :
    comp (c (cr := cr) (β := β) n 0 (by omega)) (omInv (n + 2)) = c n (n + 1) (by omega) := by
  rw [← c_last_om n, comp_assoc, om_omInv (n + 2) (by omega), comp_id]

theorem c_j_om (n j : Nat) (hj1 : 1 ≤ j) (hj : j ≤ n) :
    comp (c (cr := cr) (β := β) (n + 1) j (by omega)) (om (n + 3)) =
    comp (om (n + 1)) (c (n + 1) (j + 1) (by omega)) := by
  unfold om
  rw [comp_assoc (c (n + 1) 1 _), cdag0_c (n + 1) (j + 1) (by omega) (by omega)]
  rw [← comp_assoc (c (n + 1) 1 _), ← comp_assoc (c (n + 1) j _)]
  have hcc : comp (c (cr := cr) (β := β) (n + 1) 1 (by omega)) (c (n + 3) (j + 2) (by omega)) =
             comp (c (n + 1) j (by omega)) (c (n + 3) 1 (by omega)) := by
    have h := c_c_le (cr := cr) (β := β) (n + 1) 1 (j + 2) (by omega) (by omega) (by omega)
    simpa using h
  rw [hcc]

theorem c_j1_omInv (n j : Nat) (hj1 : 1 ≤ j) (hj : j ≤ n) :
    comp (c (cr := cr) (β := β) (n + 1) (j + 1) (by omega)) (omInv (n + 3)) =
    comp (omInv (n + 1)) (c (n + 1) j (by omega)) := by
  have h := congrArg (fun x => comp (omInv (n + 1)) (comp x (omInv (n + 3)))) (c_j_om (cr := cr) (β := β) n j hj1 hj)
  rw [comp_assoc (c (n + 1) j _), om_omInv (n + 3) (by omega), comp_id] at h
  rw [comp_assoc (om (n + 1)), ← comp_assoc (omInv (n + 1)) (om (n + 1)), omInv_om (n + 1) (by omega), id_comp] at h
  exact h.symm

theorem om_cdag1 (n : Nat) :
    comp (om (cr := cr) (β := β) (n + 2)) (cdag n 1 (by omega)) = cdag n 0 (by omega) := by
  unfold om
  rw [comp_assoc, cdag0_cdag n 1 (by omega) (by omega), ← comp_assoc]
  rw [c_cdag_adj1 (n + 2) 1 (by omega) (by omega), id_comp]

theorem omInv_cdag0 (n : Nat) :
    comp (omInv (cr := cr) (β := β) (n + 2)) (cdag n 0 (by omega)) = cdag n 1 (by omega) := by
  rw [← om_cdag1 n, ← comp_assoc, omInv_om (n + 2) (by omega), id_comp]

theorem om_cdag0_eq_cdag_last (n : Nat) :
    comp (om (cr := cr) (β := β) (n + 2)) (cdag n 0 (by omega)) = cdag n (n + 1) (by omega) := by
  cases n with
  | zero =>
    have h1 : comp (omInv (cr := cr) (β := β) 2) (cdag 0 1 (by omega)) =
              comp (om 2) (cdag 0 1 (by omega)) := by
      unfold omInv
      rw [comp_assoc, cdag_cdag_le 0 1 1 (by omega) (by omega) (by omega)]
      rw [← comp_assoc, ← om_eq_c0_cdag_last 2]
    rw [← om_cdag1 0, ← h1, ← comp_assoc, om_omInv 2 (by omega), id_comp]
  | succ m =>
    have hinv : comp (omInv (cr := cr) (β := β) (m + 3)) (cdag (m + 1) (m + 2) (by omega)) =
                cdag (m + 1) 0 (by omega) := by
      rw [omInv_eq_c_last_cdag0 (m + 3), comp_assoc]
      rw [cdag0_cdag (m + 1) (m + 2) (by omega) (by omega)]
      rw [← comp_assoc, c_cdag_adj2 (m + 3) (m + 3) (by omega) (by omega), id_comp]
    rw [← hinv, ← comp_assoc, om_omInv (m + 3) (by omega), id_comp]

theorem cdag_j_om (n j : Nat) (hj1 : 1 ≤ j) (hj : j ≤ n + 1) :
    comp (cdag (cr := cr) (β := β) (n + 1) j (by omega)) (om (n + 1)) =
    comp (om (n + 3)) (cdag (n + 1) (j + 1) (by omega)) := by
  unfold om
  rw [← comp_assoc]
  have hcc : comp (cdag (cr := cr) (β := β) (n + 1) j (by omega)) (c (n + 1) 1 (by omega)) =
             comp (c (n + 3) 1 (by omega)) (cdag (n + 3) (j + 2) (by omega)) := by
    cases Nat.eq_or_lt_of_le hj1 with
    | inl h => subst h; exact cdag_c_eq1 (n + 1) 1 (by omega) (by omega)
    | inr h => exact base_eq (.rel_25c_gt (n + 1) j 1 (by omega) (by omega) (by omega))
  rw [hcc, comp_assoc, ← cdag0_cdag (n + 1) (j + 1) (by omega) (by omega), ← comp_assoc]

theorem omInv_cdag_j (n j : Nat) (hj1 : 1 ≤ j) (hj : j ≤ n + 1) :
    comp (omInv (cr := cr) (β := β) (n + 3)) (cdag (n + 1) j (by omega)) =
    comp (cdag (n + 1) (j + 1) (by omega)) (omInv (n + 1)) := by
  have h := congrArg (fun x => comp (omInv (n + 3)) (comp x (omInv (n + 1)))) (cdag_j_om (cr := cr) (β := β) n j hj1 hj)
  rw [comp_assoc (cdag (n + 1) j _), om_omInv (n + 1) (by omega), comp_id] at h
  rw [comp_assoc (om (n + 3)), ← comp_assoc (omInv (n + 3)) (om (n + 3)), omInv_om (n + 3) (by omega), id_comp] at h
  exact h

@[reducible] def twoMul : Nat → Nat
  | 0 => 0
  | r + 1 => twoMul r + 2

theorem twoMul_eq (r : Nat) : twoMul r = 2 * r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [twoMul, ih]; omega

-- Power of c_0^dag: cdag0Pow N r in L (N + twoMul r) N
def cdag0Pow (N : Nat) : (r : Nat) → L cr β (N + twoMul r) N
  | 0 => id N
  | r + 1 => comp (cdag (N + twoMul r) 0 (by omega)) (cdag0Pow N r)

theorem cdag_last_cdag0Pow (N r : Nat) :
    comp (cdag (cr := cr) (β := β) (N + twoMul r) (N + r + 1) (by have := twoMul_eq r; omega)) (cdag0Pow N r) =
    comp (c (N + twoMul r + 2) (r + 1) (by have := twoMul_eq r; omega)) (cdag0Pow N (r + 2)) := by
  induction r with
  | zero =>
    change comp (cdag N (N + 1) _) (id N) =
           comp (c (N + 2) 1 _) (comp (cdag (N + 2) 0 _) (comp (cdag N 0 _) (id N)))
    rw [comp_id, comp_id, ← comp_assoc]
    exact (om_cdag0_eq_cdag_last N).symm
  | succ r ih =>
    have htm := twoMul_eq r
    have hstep : cdag0Pow (cr := cr) (β := β) N (r + 1) =
                 comp (cdag (N + twoMul r) 0 (by omega)) (cdag0Pow N r) := rfl
    have hstep2 : cdag0Pow (cr := cr) (β := β) N (r + 3) =
                  comp (cdag (N + twoMul r + 4) 0 (by omega)) (cdag0Pow N (r + 2)) := rfl
    change comp (cdag (cr := cr) (β := β) (N + twoMul r + 2) (N + r + 2) (by omega)) (cdag0Pow N (r + 1)) =
           comp (c (N + twoMul r + 4) (r + 2) (by omega)) (cdag0Pow N (r + 3))
    rw [hstep, ← comp_assoc]
    have hf : comp (cdag (cr := cr) (β := β) (N + twoMul r + 2) (N + r + 2) (by omega))
                   (cdag (N + twoMul r) 0 (by omega)) =
              comp (cdag (N + twoMul r + 2) 0 (by omega))
                   (cdag (N + twoMul r) (N + r + 1) (by omega)) := by
      have h := (cdag0_cdag (cr := cr) (β := β) (N + twoMul r) (N + r + 1) (by omega) (by omega)).symm
      simpa [Nat.add_assoc] using h
    rw [hf, comp_assoc, ih, ← comp_assoc]
    have hg := cdag0_c (cr := cr) (β := β) (N + twoMul r + 2) (r + 1) (by omega) (by omega)
    rw [hg, comp_assoc, ← hstep2]

def castRight {N M M' : Nat} (h : M = M') (x : L cr β N M) : L cr β N M' := h ▸ x
def castLeft {N N' M : Nat} (h : N = N') (x : L cr β N M) : L cr β N' M := h ▸ x

@[simp] theorem castRight_rfl {N M : Nat} (x : L cr β N M) : castRight rfl x = x := rfl
@[simp] theorem castLeft_rfl {N M : Nat} (x : L cr β N M) : castLeft rfl x = x := rfl

theorem comp_castRight {N M K K' : Nat} (h : K = K') (x : L cr β N M) (y : L cr β M K) :
    comp x (castRight h y) = castRight h (comp x y) := by
  subst h; rfl

theorem castLeft_comp {N N' M K : Nat} (h : N = N') (x : L cr β N M) (y : L cr β M K) :
    comp (castLeft h x) y = castLeft h (comp x y) := by
  subst h; rfl

theorem comp_castMiddle {N M M' K : Nat} (h : M = M') (x : L cr β N M) (y : L cr β M' K) :
    comp (castRight h x) y = comp x (castLeft h.symm y) := by
  subst h; rfl

theorem castLeft_castLeft {N₁ N₂ N₃ M : Nat} (h₁ : N₁ = N₂) (h₂ : N₂ = N₃) (x : L cr β N₁ M) :
    castLeft h₂ (castLeft h₁ x) = castLeft (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

theorem castRight_castRight {N M₁ M₂ M₃ : Nat} (h₁ : M₁ = M₂) (h₂ : M₂ = M₃) (x : L cr β N M₁) :
    castRight h₂ (castRight h₁ x) = castRight (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

theorem castLeft_castRight {N₁ N₂ M₁ M₂ : Nat} (hN : N₁ = N₂) (hM : M₁ = M₂) (x : L cr β N₁ M₁) :
    castLeft hN (castRight hM x) = castRight hM (castLeft hN x) := by
  subst hN; subst hM; rfl

theorem castRight_castLeft {N₁ N₂ M₁ M₂ : Nat} (hM : M₁ = M₂) (hN : N₁ = N₂) (x : L cr β N₁ M₁) :
    castRight hM (castLeft hN x) = castLeft hN (castRight hM x) := by
  subst hN; subst hM; rfl

theorem castRight_comp {N M K K' : Nat} (h : K = K') (x : L cr β N M) (y : L cr β M K) :
    castRight h (comp x y) = comp x (castRight h y) := by
  subst h; rfl

theorem castLeft_id {N N' : Nat} (h : N = N') :
    castLeft (cr := cr) (β := β) h (id N) = castRight h.symm (id N') := by
  subst h; rfl

theorem om_congr {N M : Nat} (h : N = M) :
    castLeft (cr := cr) (β := β) h (om N) = castRight h.symm (om M) := by
  subst h; rfl

theorem omInv_congr {N M : Nat} (h : N = M) :
    castLeft (cr := cr) (β := β) h (omInv N) = castRight h.symm (omInv M) := by
  subst h; rfl

theorem c_congr {N M j : Nat} (h : N = M) (hj : j < N + 2) :
    castLeft (cr := cr) (β := β) h (castRight (by omega : N + 2 = M + 2) (c N j hj)) = c M j (by omega) := by
  subst h; rfl

theorem cdag_idx_congr {N j₁ j₂ : Nat} (h : j₁ = j₂) (h1 : j₁ < N + 2) (h2 : j₂ < N + 2) :
    cdag (cr := cr) (β := β) N j₁ h1 = cdag N j₂ h2 := by
  subst h; rfl

theorem c_idx_congr {N j₁ j₂ : Nat} (h : j₁ = j₂) (h1 : j₁ < N + 2) (h2 : j₂ < N + 2) :
    c (cr := cr) (β := β) N j₁ h1 = c N j₂ h2 := by
  subst h; rfl

theorem cdag_congr {N M j : Nat} (h : N = M) (hj : j < N + 2) :
    castLeft (cr := cr) (β := β) (by omega : N + 2 = M + 2) (castRight h (cdag N j hj)) = cdag M j (by omega) := by
  subst h; rfl

theorem c_comp_castLeft_cdag_adj {X Y j : Nat} (h : X = Y) (hj1 : 1 ≤ j) (hj2 : j ≤ X) :
    comp (c (cr := cr) (β := β) Y (j + 1) (by omega)) (castLeft (by omega : X + 2 = Y + 2) (cdag X j (by omega))) =
    castLeft (by omega : X = Y) (id X) := by
  subst h; exact c_cdag_adj2 X j hj1 hj2

theorem comp_castLeft_id {N M K : Nat} (h : M = K) (x : L cr β N K) :
    comp x (castLeft (cr := cr) (β := β) h (id M)) = castRight h.symm x := by
  subst h; exact comp_id x

/-! HEq-based cast elimination helpers. -/
theorem castRight_heq {N M M' : Nat} (h : M = M') (x : L cr β N M) : HEq (castRight h x) x := by
  subst h; rfl

theorem castLeft_heq {N N' M : Nat} (h : N = N') (x : L cr β N M) : HEq (castLeft h x) x := by
  subst h; rfl

theorem comp_heq {N N' M M' K K' : Nat} (hN : N = N') (hM : M = M') (hK : K = K')
    (x : L cr β N M) (x' : L cr β N' M') (y : L cr β M K) (y' : L cr β M' K')
    (hx : HEq x x') (hy : HEq y y') : HEq (comp x y) (comp x' y') := by
  subst hN; subst hM; subst hK; cases hx; cases hy; rfl

theorem c_heq {n n' j : Nat} (h : n = n') (hj : j < n + 2) (hj' : j < n' + 2) :
    HEq (c (cr := cr) (β := β) n j hj) (c (cr := cr) (β := β) n' j hj') := by
  subst h; rfl

theorem cdag_heq {n n' j : Nat} (h : n = n') (hj : j < n + 2) (hj' : j < n' + 2) :
    HEq (cdag (cr := cr) (β := β) n j hj) (cdag (cr := cr) (β := β) n' j hj') := by
  subst h; rfl

theorem id_heq {n n' : Nat} (h : n = n') : HEq (id (cr := cr) (β := β) n) (id (cr := cr) (β := β) n') := by
  subst h; rfl

theorem om_heq {n n' : Nat} (h : n = n') : HEq (om (cr := cr) (β := β) n) (om (cr := cr) (β := β) n') := by
  subst h; rfl

theorem c_last_om_eq (n : Nat) :
    comp (c (cr := cr) (β := β) (n + 1) (n + 2) (by omega)) (omInv (n + 3)) =
    comp (omInv (n + 1)) (c (n + 1) (n + 1) (by omega)) := by
  have h : comp (c (cr := cr) (β := β) (n + 1) (n + 1) (by omega)) (om (n + 3)) =
           comp (om (n + 1)) (c (n + 1) (n + 2) (by omega)) := by
    rw [om_eq_c0_cdag_last (n + 3), ← comp_assoc]
    have h1 : comp (c (cr := cr) (β := β) (n + 1) (n + 1) (by omega)) (c (n + 3) 0 (by omega)) =
              comp (c (n + 1) 0 (by omega)) (c (n + 3) (n + 2) (by omega)) :=
      (c0_c (n + 1) (n + 2) (by omega) (by omega)).symm
    rw [h1, comp_assoc, c_cdag_le (n + 1) (n + 2) (n + 4) (by omega) (by omega) (by omega), ← comp_assoc]
    simpa using congrArg (fun x => comp x (c (n + 1) (n + 2) (by omega))) (om_eq_c0_cdag_last (n + 1)).symm
  have h2 := congrArg (fun x => comp (omInv (n + 1)) (comp x (omInv (n + 3)))) h
  rw [comp_assoc (c (n + 1) (n + 1) _), om_omInv (n + 3) (by omega), comp_id] at h2
  rw [comp_assoc (om (n + 1)), ← comp_assoc (omInv (n + 1)) (om (n + 1)), omInv_om (n + 1) (by omega), id_comp] at h2
  exact h2.symm

theorem cdag_1_cdag0Pow (N r : Nat) :
    comp (c (cr := cr) (β := β) (N + twoMul r + 2) (N + r + 3) (by have := twoMul_eq r; omega)) (cdag0Pow N (r + 2)) =
    comp (cdag (N + twoMul r) (r + 1) (by have := twoMul_eq r; omega)) (cdag0Pow N r) := by
  induction r with
  | zero =>
    change comp (c (cr := cr) (β := β) (N + 2) (N + 3) (by omega)) (comp (cdag (N + 2) 0 (by omega)) (comp (cdag N 0 (by omega)) (id N))) =
           comp (cdag N 1 (by omega)) (id N)
    rw [comp_id, comp_id, ← comp_assoc, ← omInv_eq_c_last_cdag0 (N + 2), omInv_cdag0 N]
  | succ r ih =>
    have htm := twoMul_eq r
    have hstep : cdag0Pow (cr := cr) (β := β) N (r + 3) =
                 comp (cdag (N + twoMul r + 4) 0 (by omega)) (cdag0Pow N (r + 2)) := rfl
    have hstep2 : cdag0Pow (cr := cr) (β := β) N (r + 1) =
                  comp (cdag (N + twoMul r) 0 (by omega)) (cdag0Pow N r) := rfl
    change comp (c (cr := cr) (β := β) (N + twoMul r + 4) (N + r + 4) (by omega)) (cdag0Pow N (r + 3)) =
           comp (cdag (N + twoMul r + 2) (r + 2) (by omega)) (cdag0Pow N (r + 1))
    rw [hstep, ← comp_assoc]
    have hc : comp (c (cr := cr) (β := β) (N + twoMul r + 4) (N + r + 4) (by omega)) (cdag (N + twoMul r + 4) 0 (by omega)) =
              comp (cdag (N + twoMul r + 2) 0 (by omega)) (c (N + twoMul r + 2) (N + r + 3) (by omega)) :=
      (cdag0_c (N + twoMul r + 2) (N + r + 3) (by omega) (by omega)).symm
    rw [hc, comp_assoc, ih, ← comp_assoc, cdag0_cdag (N + twoMul r) (r + 1) (by omega) (by omega), comp_assoc, ← hstep2]

@[reducible] def sumAcc (b : Nat) : List Nat → Nat
  | [] => b
  | n :: ns => sumAcc (b + n) ns

theorem sumAcc_add (b d : Nat) (Ns : List Nat) : sumAcc (b + d) Ns = sumAcc b Ns + d := by
  induction Ns generalizing b with
  | nil => rfl
  | cons n ns ih =>
    change sumAcc (b + d + n) ns = sumAcc (b + n) ns + d
    rw [show b + d + n = b + n + d by omega]
    exact ih (b + n)

theorem sumAcc_append (b : Nat) (a c : List Nat) : sumAcc b (a ++ c) = sumAcc (sumAcc b a) c := by
  induction a generalizing b with
  | nil => rfl
  | cons x xs ih => exact ih (b + x)

theorem le_sumAcc (b : Nat) (Ns : List Nat) : b ≤ sumAcc b Ns := by
  have := sumAcc_add 0 b Ns
  rw [Nat.zero_add] at this
  omega

@[reducible] def cChainOk (b p : Nat) : List Nat → Prop
  | [] => True
  | N :: rest => p ≤ sumAcc (b + N) rest + 1 ∧ cChainOk (b + N) (p + N) rest

theorem cChainOk_le (b p : Nat) (h : p ≤ b + 1) (Ns : List Nat) : cChainOk b p Ns := by
  induction Ns generalizing b p with
  | nil => trivial
  | cons N rest ih =>
    refine ⟨?_, ih (b + N) (p + N) (by omega)⟩
    have := sumAcc_add 0 (b + N) rest
    rw [Nat.zero_add] at this
    omega

theorem cChainOk_snoc_pos (b p : Nat) (h : p ≤ b + 2) (Ns : List Nat) (nb : Nat) :
    cChainOk b p (Ns ++ [nb + 1]) := by
  induction Ns generalizing b p with
  | nil => exact ⟨by simp [sumAcc]; omega, trivial⟩
  | cons N rest ih =>
    refine ⟨?_, ih (b + N) (p + N) (by omega)⟩
    change p ≤ sumAcc (b + N) (rest ++ [nb + 1]) + 1
    rw [sumAcc_append]
    have := sumAcc_add 0 (b + N) rest
    rw [Nat.zero_add] at this
    simp [sumAcc]; omega

theorem cChainOk_shift (b₁ b₂ p : Nat) (hb : b₁ ≤ b₂) (Ns : List Nat) (h : cChainOk b₁ p Ns) :
    cChainOk b₂ p Ns := by
  induction Ns generalizing b₁ b₂ p with
  | nil => trivial
  | cons N rest ih =>
    refine ⟨?_, ih (b₁ + N) (b₂ + N) (p + N) (by omega) h.2⟩
    have h1 : sumAcc (b₁ + N) rest = sumAcc 0 rest + (b₁ + N) := by
      have := sumAcc_add 0 (b₁ + N) rest; rwa [Nat.zero_add] at this
    have h2 : sumAcc (b₂ + N) rest = sumAcc 0 rest + (b₂ + N) := by
      have := sumAcc_add 0 (b₂ + N) rest; rwa [Nat.zero_add] at this
    have := h.1; omega

def cChainAt (base pref : Nat) : (Ns : List Nat) → cChainOk base pref Ns →
    L cr β (sumAcc base Ns) (sumAcc base Ns + twoMul Ns.length)
  | [], _ => id base
  | N :: rest, h =>
    comp (cChainAt (base + N) (pref + N) rest h.2)
      (c (sumAcc (base + N) rest + twoMul rest.length) pref
        (by have := twoMul_eq rest.length; have := h.1; omega))

theorem cChainAt_cons (b p N : Nat) (rest : List Nat) (h : cChainOk b p (N :: rest)) :
    cChainAt (cr := cr) (β := β) b p (N :: rest) h =
    comp (cChainAt (b + N) (p + N) rest h.2)
      (c (sumAcc (b + N) rest + twoMul rest.length) p
        (by have := twoMul_eq rest.length; have := h.1; omega)) := rfl

theorem cChainAt_heq {b b' p : Nat} (hb : b = b') (Ns : List Nat) (h : cChainOk b p Ns) (h' : cChainOk b' p Ns) :
    HEq (cChainAt (cr := cr) (β := β) b p Ns h) (cChainAt (cr := cr) (β := β) b' p Ns h') := by
  subst hb; rfl

theorem c_last_comp_cChainAt (b₁ b₂ p : Nat) (hb : b₂ = b₁ + 2) (hp : 1 ≤ p)
    (Ns : List Nat) (h1 : cChainOk b₁ p Ns) (h2 : cChainOk b₂ p Ns)
    (heq : sumAcc b₂ Ns = sumAcc b₁ Ns + 2 := by rw [hb, sumAcc_add]) :
    comp (c (cr := cr) (β := β) (sumAcc b₁ Ns) (sumAcc b₁ Ns + 1) (by omega))
      (castLeft heq (cChainAt b₂ p Ns h2)) =
    castRight (by omega : sumAcc b₁ Ns + twoMul Ns.length + 2 = sumAcc b₂ Ns + twoMul Ns.length)
      (comp (cChainAt b₁ p Ns h1)
        (c (sumAcc b₁ Ns + twoMul Ns.length) (sumAcc b₁ Ns + twoMul Ns.length + 1) (by omega))) := by
  induction Ns generalizing b₁ b₂ p with
  | nil =>
    dsimp only [sumAcc, List.length, twoMul, cChainAt] at heq ⊢
    subst hb
    rw [castLeft_rfl, id_comp, comp_id, castRight_rfl]
    simp only [Nat.add_zero]
  | cons N rest ih =>
    have htm := twoMul_eq rest.length
    have heq' : sumAcc (b₂ + N) rest = sumAcc (b₁ + N) rest + 2 := heq
    have h1_1 : p ≤ sumAcc (b₁ + N) rest + 1 := h1.1
    have h2_1 : p ≤ sumAcc (b₂ + N) rest + 1 := h2.1
    have ih' := ih (b₁ + N) (b₂ + N) (p + N) (by omega) (by omega) h1.2 h2.2 heq'
    dsimp only [cChainAt]
    rw [← castLeft_comp, ← comp_assoc, ih', comp_castMiddle, comp_assoc]
    have hge : comp (c (cr := cr) (β := β) (sumAcc (b₁ + N) rest + twoMul rest.length)
        (sumAcc (b₁ + N) rest + twoMul rest.length + 1) (by omega))
        (castLeft (by omega : sumAcc (b₂ + N) rest + twoMul rest.length =
            sumAcc (b₁ + N) rest + twoMul rest.length + 2)
          (c (sumAcc (b₂ + N) rest + twoMul rest.length) p (by omega))) =
        castRight (by omega : sumAcc (b₁ + N) rest + twoMul rest.length + 4 =
            sumAcc (b₂ + N) rest + twoMul rest.length + 2)
          (comp (c (sumAcc (b₁ + N) rest + twoMul rest.length) p (by omega))
            (c (sumAcc (b₁ + N) rest + twoMul rest.length + 2)
              (sumAcc (b₁ + N) rest + twoMul rest.length + 3) (by omega))) := by
      have hc := c_congr (cr := cr) (β := β)
        (N := sumAcc (b₁ + N) rest + twoMul rest.length + 2)
        (M := sumAcc (b₂ + N) rest + twoMul rest.length)
        (by omega) (by omega : p < sumAcc (b₁ + N) rest + twoMul rest.length + 2 + 2)
      rw [← hc, castLeft_castLeft, castLeft_rfl, ← castRight_comp]
      congr 1
      have hres := c_c_ge (cr := cr) (β := β) (sumAcc (b₁ + N) rest + twoMul rest.length)
        (sumAcc (b₁ + N) rest + twoMul rest.length + 1) p (by omega) (by omega) (by omega)
      simpa using hres
    rw [hge, ← castRight_comp, ← comp_assoc]
    rfl

theorem c1_comp_cChainAt (b₁ b₂ p₁ p₂ : Nat) (hb : b₂ = b₁ + 2) (hp : p₂ = p₁ + 2) (hp1 : 1 ≤ p₁)
    (Ns : List Nat) (h1 : cChainOk b₂ p₂ Ns) (h2 : cChainOk b₁ p₁ Ns)
    (heq : sumAcc b₂ Ns = sumAcc b₁ Ns + 2 := by rw [hb, sumAcc_add]) :
    comp (c (cr := cr) (β := β) (sumAcc b₁ Ns) 1 (by omega))
      (castLeft heq (cChainAt b₂ p₂ Ns h1)) =
    castRight (by omega : sumAcc b₁ Ns + twoMul Ns.length + 2 = sumAcc b₂ Ns + twoMul Ns.length)
      (comp (cChainAt b₁ p₁ Ns h2) (c (sumAcc b₁ Ns + twoMul Ns.length) 1 (by omega))) := by
  induction Ns generalizing b₁ b₂ p₁ p₂ with
  | nil =>
    dsimp only [sumAcc, List.length, twoMul, cChainAt] at heq ⊢
    subst hb
    rw [castLeft_rfl, id_comp, comp_id, castRight_rfl]
    simp only [Nat.add_zero]
  | cons N rest ih =>
    have htm := twoMul_eq rest.length
    have heq' : sumAcc (b₂ + N) rest = sumAcc (b₁ + N) rest + 2 := heq
    have h1_1 : p₂ ≤ sumAcc (b₂ + N) rest + 1 := h1.1
    have h2_1 : p₁ ≤ sumAcc (b₁ + N) rest + 1 := h2.1
    have ih' := ih (b₁ + N) (b₂ + N) (p₁ + N) (p₂ + N) (by omega) (by omega) (by omega) h1.2 h2.2 heq'
    dsimp only [cChainAt]
    rw [← castLeft_comp, ← comp_assoc, ih', comp_castMiddle, comp_assoc]
    have hle : comp (c (cr := cr) (β := β) (sumAcc (b₁ + N) rest + twoMul rest.length) 1 (by omega))
        (castLeft (by omega : sumAcc (b₂ + N) rest + twoMul rest.length =
            sumAcc (b₁ + N) rest + twoMul rest.length + 2)
          (c (sumAcc (b₂ + N) rest + twoMul rest.length) p₂ (by omega))) =
        castRight (by omega : sumAcc (b₁ + N) rest + twoMul rest.length + 4 =
            sumAcc (b₂ + N) rest + twoMul rest.length + 2)
          (comp (c (sumAcc (b₁ + N) rest + twoMul rest.length) p₁ (by omega))
            (c (sumAcc (b₁ + N) rest + twoMul rest.length + 2) 1 (by omega))) := by
      have hc := c_congr (cr := cr) (β := β)
        (N := sumAcc (b₁ + N) rest + twoMul rest.length + 2)
        (M := sumAcc (b₂ + N) rest + twoMul rest.length)
        (by omega) (by omega : p₂ < sumAcc (b₁ + N) rest + twoMul rest.length + 2 + 2)
      rw [← hc, castLeft_castLeft, castLeft_rfl, ← castRight_comp]
      congr 1
      have hres := c_c_le (cr := cr) (β := β) (sumAcc (b₁ + N) rest + twoMul rest.length)
        1 p₂ (by omega) (by omega) (by omega)
      simpa [hp] using hres
    rw [hle, ← castRight_comp, ← comp_assoc]
    rfl

theorem cChainAt_snoc (b₁ b₂ p : Nat) (Ns : List Nat) (Nb : Nat) (hb : b₂ = b₁ + Nb + 2)
    (h1 : cChainOk b₁ p (Ns ++ [Nb])) (h2 : cChainOk b₂ p Ns)
    (hc : p + sumAcc 0 Ns ≤ sumAcc b₁ Ns + Nb + 1)
    (heq : sumAcc b₂ Ns = sumAcc b₁ (Ns ++ [Nb]) + 2 := by
      rw [hb, sumAcc_append, sumAcc_add]; simp [sumAcc]; omega) :
    cChainAt (cr := cr) (β := β) b₁ p (Ns ++ [Nb]) h1 =
    castLeft (by rw [sumAcc_append] :
        sumAcc b₁ Ns + Nb = sumAcc b₁ (Ns ++ [Nb]))
      (castRight (by rw [heq, List.length_append, twoMul_eq, twoMul_eq]; simp; omega :
          sumAcc b₂ Ns + twoMul Ns.length = sumAcc b₁ (Ns ++ [Nb]) + twoMul (Ns ++ [Nb]).length)
        (comp (c (sumAcc b₁ Ns + Nb) (p + sumAcc 0 Ns) (by omega))
          (castLeft (by rw [heq, sumAcc_append] :
              sumAcc b₂ Ns = sumAcc b₁ Ns + Nb + 2)
            (cChainAt b₂ p Ns h2)))) := by
  induction Ns generalizing b₁ b₂ p with
  | nil =>
    dsimp only [List.nil_append, sumAcc, List.length, twoMul, cChainAt] at heq ⊢
    subst hb
    rw [id_comp, comp_castLeft_id, castRight_castRight, castRight_rfl, castLeft_rfl]
    simp only [Nat.add_zero]
  | cons N rest ih =>
    have htm := twoMul_eq rest.length
    have hsum_r : sumAcc (b₁ + N) (rest ++ [Nb]) = sumAcc (b₁ + N) rest + Nb := by
      rw [sumAcc_append]
    have hlen_r : (rest ++ [Nb]).length = rest.length + 1 := by simp
    have htm2 : twoMul (rest ++ [Nb]).length = 2 * rest.length + 2 := by
      rw [hlen_r, twoMul_eq]; omega
    have h1_1 : p ≤ sumAcc (b₁ + N) rest + Nb + 1 := by
      have htmp := h1.1
      change p ≤ sumAcc (b₁ + N) (rest ++ [Nb]) + 1 at htmp
      rw [hsum_r] at htmp; exact htmp
    have heq' : sumAcc (b₂ + N) rest = sumAcc (b₁ + N) (rest ++ [Nb]) + 2 := heq
    have hsum_0 : sumAcc 0 (N :: rest) = N + sumAcc 0 rest := by
      change sumAcc (0 + N) rest = N + sumAcc 0 rest
      rw [Nat.zero_add]
      have := sumAcc_add 0 N rest
      rw [Nat.zero_add] at this
      omega
    have hc' : (p + N) + sumAcc 0 rest ≤ sumAcc (b₁ + N) rest + Nb + 1 := by
      have htmp : p + sumAcc 0 (N :: rest) ≤ sumAcc (b₁ + N) rest + Nb + 1 := hc
      rw [hsum_0] at htmp; omega
    have ih' := ih (b₁ + N) (b₂ + N) (p + N) (by omega) h1.2 h2.2 hc' heq'
    change comp (cChainAt (b₁ + N) (p + N) (rest ++ [Nb]) h1.2)
      (c (sumAcc (b₁ + N) (rest ++ [Nb]) + twoMul (rest ++ [Nb]).length) p
        (by rw [hsum_r]; omega)) = _
    rw [ih', castLeft_comp, comp_castMiddle, comp_assoc]
    have hc_eq : comp (castLeft (by omega :
            sumAcc (b₂ + N) rest = sumAcc (b₁ + N) rest + Nb + 2)
          (cChainAt (cr := cr) (β := β) (b₂ + N) (p + N) rest h2.2))
        (castLeft (by rw [heq', hsum_r]; omega :
            sumAcc (b₁ + N) (rest ++ [Nb]) + twoMul (rest ++ [Nb]).length =
            sumAcc (b₂ + N) rest + twoMul rest.length)
          (c (sumAcc (b₁ + N) (rest ++ [Nb]) + twoMul (rest ++ [Nb]).length) p
            (by rw [hsum_r]; omega))) =
        castLeft (by omega : sumAcc (b₂ + N) rest = sumAcc (b₁ + N) rest + Nb + 2)
          (castRight (by rw [heq', hsum_r]; omega :
              sumAcc (b₂ + N) rest + twoMul rest.length + 2 =
              sumAcc (b₁ + N) (rest ++ [Nb]) + twoMul (rest ++ [Nb]).length + 2)
            (comp (cChainAt (b₂ + N) (p + N) rest h2.2)
              (c (sumAcc (b₂ + N) rest + twoMul rest.length) p (by have := h2.1; omega)))) := by
      have hc0 := c_congr (cr := cr) (β := β)
        (N := sumAcc (b₁ + N) (rest ++ [Nb]) + twoMul (rest ++ [Nb]).length)
        (M := sumAcc (b₂ + N) rest + twoMul rest.length)
        (j := p)
        (by rw [heq', hsum_r]; omega)
        (by rw [hsum_r]; omega)
      rw [← hc0, castLeft_castRight, castLeft_castRight, ← castRight_comp, castLeft_castRight, castRight_castRight, castRight_rfl, ← castLeft_comp]
    rw [hc_eq, castLeft_castRight, ← castRight_comp]
    congr 1; congr 1
    have hidx : p + N + sumAcc 0 rest = p + sumAcc 0 (N :: rest) := by rw [hsum_0]; omega
    have hsub : ∀ (J1 J2 : Nat) (hJ : J1 = J2) (hj1 : J1 < sumAcc (b₁ + N) rest + Nb + 2) (hj2 : J2 < sumAcc (b₁ + N) rest + Nb + 2),
        c (cr := cr) (β := β) (sumAcc (b₁ + N) rest + Nb) J1 hj1 =
        c (sumAcc (b₁ + N) rest + Nb) J2 hj2 := by
      intro J1 J2 hJ _ _; subst hJ; rfl
    rw [hsub (p + N + sumAcc 0 rest) (p + sumAcc 0 (N :: rest)) hidx _ _]
    rfl

theorem cChainAt_comp_cdag (b₁ b₂ : Nat) (nb : Nat) (hb : b₂ = b₁ + nb + 1) (hb1 : 1 ≤ b₁)
    (Ns : List Nat) (h1 : cChainOk b₁ b₁ (Ns ++ [nb + 1])) (h2 : cChainOk b₂ b₁ Ns)
    (heq : sumAcc b₂ Ns = sumAcc b₁ Ns + nb + 1 := by rw [hb, sumAcc_add]; omega) :
    comp (cChainAt (cr := cr) (β := β) b₁ b₁ (Ns ++ [nb + 1]) h1)
      (castLeft (by rw [sumAcc_append, List.length_append, twoMul_eq, twoMul_eq]; simp [sumAcc]; omega :
          sumAcc b₁ Ns + nb + twoMul Ns.length + 3 =
          sumAcc b₁ (Ns ++ [nb + 1]) + twoMul (Ns ++ [nb + 1]).length)
        (cdag (sumAcc b₁ Ns + nb + twoMul Ns.length + 1)
          (sumAcc b₁ Ns + twoMul Ns.length + 1)
          (by have := twoMul_eq Ns.length; omega))) =
    castLeft (by rw [sumAcc_append]; simp [sumAcc]; omega :
        sumAcc b₂ Ns = sumAcc b₁ (Ns ++ [nb + 1]))
      (castRight (by omega : sumAcc b₂ Ns + twoMul Ns.length = sumAcc b₁ Ns + nb + twoMul Ns.length + 1)
        (cChainAt b₂ b₁ Ns h2)) := by
  induction Ns generalizing b₁ b₂ with
  | nil =>
    dsimp only [List.nil_append, sumAcc, List.length, twoMul, cChainAt] at heq ⊢
    subst hb
    rw [id_comp, castLeft_rfl, castLeft_rfl, castRight_rfl]
    exact c_cdag_adj1 (b₁ + nb + 1) b₁ hb1 (by omega)
  | cons N rest ih =>
    have htm := twoMul_eq rest.length
    have hsum_a : sumAcc (b₁ + N) (rest ++ [nb + 1]) = sumAcc (b₁ + N) rest + nb + 1 := by
      rw [sumAcc_append]; simp [sumAcc]; omega
    have hlen_a : twoMul (rest ++ [nb + 1]).length = twoMul rest.length + 2 := by
      rw [List.length_append, twoMul_eq, twoMul_eq]; simp; omega
    have h1_1 : b₁ ≤ sumAcc (b₁ + N) rest + nb + 2 := by
      have htmp := h1.1
      change b₁ ≤ sumAcc (b₁ + N) (rest ++ [nb + 1]) + 1 at htmp
      rw [hsum_a] at htmp; omega
    have heq' : sumAcc (b₂ + N) rest = sumAcc (b₁ + N) rest + nb + 1 := heq
    have ih' := ih (b₁ + N) (b₂ + N) (by omega) (by omega) h1.2 h2.2 heq'
    change comp (comp (cChainAt (b₁ + N) (b₁ + N) (rest ++ [nb + 1]) h1.2)
        (c (sumAcc (b₁ + N) (rest ++ [nb + 1]) + twoMul (rest ++ [nb + 1]).length) b₁
          (by rw [hsum_a, hlen_a]; omega)))
      (castLeft _ (cdag (sumAcc (b₁ + N) rest + nb + twoMul rest.length + 3)
        (sumAcc (b₁ + N) rest + twoMul rest.length + 3) _)) = _
    rw [comp_assoc]
    have hle : comp (c (cr := cr) (β := β) (sumAcc (b₁ + N) (rest ++ [nb + 1]) + twoMul (rest ++ [nb + 1]).length) b₁
          (by rw [hsum_a, hlen_a]; omega))
        (castLeft (by rw [hsum_a, hlen_a]; omega)
          (cdag (sumAcc (b₁ + N) rest + nb + twoMul rest.length + 3)
            (sumAcc (b₁ + N) rest + twoMul rest.length + 3) (by omega))) =
        castRight (by omega : sumAcc (b₁ + N) rest + nb + twoMul rest.length + 3 =
            sumAcc (b₁ + N) rest + nb + twoMul rest.length + 3)
          (comp (castLeft (by rw [hsum_a, hlen_a]; omega)
              (cdag (sumAcc (b₁ + N) rest + nb + twoMul rest.length + 1)
                (sumAcc (b₁ + N) rest + twoMul rest.length + 1) (by omega)))
            (c (sumAcc (b₁ + N) rest + nb + twoMul rest.length + 1) b₁
              (by omega))) := by
      have hsub : ∀ (M1 M2 J2 : Nat) (hm1 : M1 = sumAcc (b₁ + N) rest + nb + twoMul rest.length + 3)
          (hm2 : M2 = sumAcc (b₁ + N) rest + nb + twoMul rest.length + 3)
          (hj2 : J2 = sumAcc (b₁ + N) rest + twoMul rest.length + 3),
          comp (c (cr := cr) (β := β) M1 b₁ (by omega))
            (castLeft (by omega : M2 + 2 = M1 + 2) (cdag M2 J2 (by omega))) =
          castRight (by omega : sumAcc (b₁ + N) rest + nb + twoMul rest.length + 3 = M2)
            (comp (castLeft (by omega : sumAcc (b₁ + N) rest + nb + twoMul rest.length + 3 = M1)
                (cdag (sumAcc (b₁ + N) rest + nb + twoMul rest.length + 1)
                  (sumAcc (b₁ + N) rest + twoMul rest.length + 1) (by omega)))
              (c (sumAcc (b₁ + N) rest + nb + twoMul rest.length + 1) b₁ (by omega))) := by
        intro M1 M2 J2 hm1 hm2 hj2
        cases hm1; cases hm2; cases hj2
        rw [castLeft_rfl, castLeft_rfl, castRight_rfl]
        have hle_b := le_sumAcc (b₁ + N) rest
        exact c_cdag_le (sumAcc (b₁ + N) rest + nb + twoMul rest.length + 1) b₁
          (sumAcc (b₁ + N) rest + twoMul rest.length + 3) (by omega) (by omega) (by omega)
      exact hsub _ _ _ (by rw [hsum_a, hlen_a]; omega) rfl rfl
    rw [hle, castRight_rfl, ← comp_assoc, ih', castLeft_comp, comp_castMiddle, castLeft_castRight]
    congr 1; congr 1
    dsimp only [cChainAt]
    have h2_1 : b₁ ≤ sumAcc (b₂ + N) rest + 1 := h2.1
    have hle_b := le_sumAcc (b₁ + N) rest
    have hc0 := c_congr (cr := cr) (β := β)
      (N := sumAcc (b₁ + N) rest + nb + twoMul rest.length + 1)
      (M := sumAcc (b₂ + N) rest + twoMul rest.length)
      (j := b₁)
      (by omega) (by omega)
    rw [← hc0, castLeft_castRight, ← castRight_comp, castLeft_castRight, castRight_castRight, castRight_rfl]

end L

/-! ## 4. Families of Modules over L(N', N) -/

structure Family {R : Type} (cr : CRing R) (β : R) : Type 1 where
  parity : Bool
  Obj : Nat → Type
  rmod : ∀ N, RMod cr (Obj N)
  act : {N' N : Nat} → L cr β N' N → Obj N → Obj N'
  act_add_left : ∀ {N' N : Nat} (d1 d2 : L cr β N' N) (u : Obj N),
    act ((L.rmod N' N).add d1 d2) u = (rmod N').add (act d1 u) (act d2 u)
  act_smul_left : ∀ {N' N : Nat} (r : R) (d1 : L cr β N' N) (u : Obj N),
    act ((L.rmod N' N).smul r d1) u = (rmod N').smul r (act d1 u)
  act_add_right : ∀ {N' N : Nat} (d1 : L cr β N' N) (u v : Obj N),
    act d1 ((rmod N).add u v) = (rmod N').add (act d1 u) (act d1 v)
  act_smul_right : ∀ {N' N : Nat} (r : R) (d1 : L cr β N' N) (u : Obj N),
    act d1 ((rmod N).smul r u) = (rmod N').smul r (act d1 u)
  act_id : ∀ {N : Nat} (u : Obj N), act (L.id N) u = u
  act_comp : ∀ {N'' N' N : Nat} (d2 : L cr β N'' N') (d1 : L cr β N' N) (u : Obj N),
    act (L.comp d2 d1) u = act d2 (act d1 u)

namespace Family
variable {R : Type} {cr : CRing R} {β : R}

def adm (F : Family cr β) (N : Nat) : Prop := (N % 2 == 1) = F.parity

theorem adm_add2 (F : Family cr β) {N : Nat} (h : F.adm N) : F.adm (N + 2) := by
  unfold adm at *; simp; exact h

theorem adm_cast {F G : Family cr β} (h : F.parity = G.parity) {N : Nat} (hN : F.adm N) : G.adm N :=
  hN.trans h

theorem act_zero_left (F : Family cr β) {N' N : Nat} (u : F.Obj N) :
    F.act (L.rmod N' N).zero u = (F.rmod N').zero := by
  have h := F.act_smul_left cr.zero (L.rmod N' N).zero u
  rw [RMod.zero_smul, RMod.zero_smul] at h
  exact h

theorem act_neg_left (F : Family cr β) {N' N : Nat} (d1 : L cr β N' N) (u : F.Obj N) :
    F.act ((L.rmod N' N).neg d1) u = (F.rmod N').neg (F.act d1 u) := by
  have h : (F.rmod N').add (F.act d1 u) (F.act ((L.rmod N' N).neg d1) u) =
           (F.rmod N').add (F.act d1 u) ((F.rmod N').neg (F.act d1 u)) := by
    rw [← F.act_add_left, RMod.add_neg, F.act_zero_left, RMod.add_neg]
  exact RMod.add_left_cancel (F.rmod N') h

def actLin (F : Family cr β) {N' N : Nat} (d1 : L cr β N' N) : RLinMap (F.rmod N) (F.rmod N') where
  toFun := F.act d1
  map_add := F.act_add_right d1
  map_smul := fun r u => F.act_smul_right r d1 u

theorem act_zero_right (F : Family cr β) {N' N : Nat} (d1 : L cr β N' N) :
    F.act d1 (F.rmod N).zero = (F.rmod N').zero :=
  (F.actLin d1).map_zero

theorem act_neg_right (F : Family cr β) {N' N : Nat} (d1 : L cr β N' N) (u : F.Obj N) :
    F.act d1 ((F.rmod N).neg u) = (F.rmod N').neg (F.act d1 u) :=
  (F.actLin d1).map_neg u

theorem act_castLeft (F : Family cr β) {N₁ N₂ M : Nat} (h : N₁ = N₂) (x : L cr β N₁ M) (u : F.Obj M) :
    F.act (L.castLeft h x) u = h ▸ F.act x u := by
  subst h; rfl

theorem adm_ofGen (F : Family cr β) {N' N : Nat} (hN' : F.adm N') (g : Gen N' N) : F.adm N := by
  cases g with
  | c n _ _ => exact F.adm_add2 hN'
  | cdag n _ _ =>
    unfold adm at *
    simpa [Nat.add_mod] using hN'

end Family

structure FamilyHom {R : Type} {cr : CRing R} {β : R} (F G : Family cr β) : Type where
  parity_eq : F.parity = G.parity
  map : ∀ {N : Nat}, F.adm N → RLinMap (F.rmod N) (G.rmod N)
  map_act : ∀ {N' N : Nat} (hN' : F.adm N') (hN : F.adm N) (d1 : L cr β N' N) (u : F.Obj N),
    (map hN').toFun (F.act d1 u) = G.act d1 ((map hN).toFun u)

structure FamilyIso {R : Type} {cr : CRing R} {β : R} (F G : Family cr β) : Type where
  toHom : FamilyHom F G
  invHom : FamilyHom G F
  left_inv : ∀ {N : Nat} (hN : F.adm N) (u : F.Obj N),
    (invHom.map (Family.adm_cast toHom.parity_eq hN)).toFun ((toHom.map hN).toFun u) = u
  right_inv : ∀ {N : Nat} (hN : G.adm N) (v : G.Obj N),
    (toHom.map (Family.adm_cast invHom.parity_eq hN)).toFun ((invHom.map hN).toFun v) = v

def FamilyIso.refl {R : Type} {cr : CRing R} {β : R} (F : Family cr β) : FamilyIso F F where
  toHom :=
    { parity_eq := rfl
      map := fun _ => { toFun := fun u => u, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
      map_act := fun _ _ _ _ => rfl }
  invHom :=
    { parity_eq := rfl
      map := fun _ => { toFun := fun u => u, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
      map_act := fun _ _ _ _ => rfl }
  left_inv := fun _ _ => rfl
  right_inv := fun _ _ => rfl

def FamilyIso.symm {R : Type} {cr : CRing R} {β : R} {F G : Family cr β}
    (e : FamilyIso F G) : FamilyIso G F where
  toHom := e.invHom
  invHom := e.toHom
  left_inv := e.right_inv
  right_inv := e.left_inv

def FamilyIso.trans {R : Type} {cr : CRing R} {β : R} {F G H : Family cr β}
    (e₁ : FamilyIso F G) (e₂ : FamilyIso G H) : FamilyIso F H where
  toHom :=
    { parity_eq := e₁.toHom.parity_eq.trans e₂.toHom.parity_eq
      map := fun hN =>
        { toFun := fun u => (e₂.toHom.map (Family.adm_cast e₁.toHom.parity_eq hN)).toFun ((e₁.toHom.map hN).toFun u)
          map_add := fun x y => by rw [(e₁.toHom.map hN).map_add, (e₂.toHom.map _).map_add]
          map_smul := fun r x => by rw [(e₁.toHom.map hN).map_smul, (e₂.toHom.map _).map_smul] }
      map_act := fun hN' hN d1 u => by
        dsimp
        rw [e₁.toHom.map_act hN' hN d1 u, e₂.toHom.map_act _ _ d1 _] }
  invHom :=
    { parity_eq := e₂.invHom.parity_eq.trans e₁.invHom.parity_eq
      map := fun hN =>
        { toFun := fun w => (e₁.invHom.map (Family.adm_cast e₂.invHom.parity_eq hN)).toFun ((e₂.invHom.map hN).toFun w)
          map_add := fun x y => by rw [(e₂.invHom.map hN).map_add, (e₁.invHom.map _).map_add]
          map_smul := fun r x => by rw [(e₂.invHom.map hN).map_smul, (e₁.invHom.map _).map_smul] }
      map_act := fun hN' hN d1 w => by
        dsimp
        rw [e₂.invHom.map_act hN' hN d1 w, e₁.invHom.map_act _ _ d1 _] }
  left_inv := fun hN u => by
    dsimp
    rw [e₂.left_inv (Family.adm_cast e₁.toHom.parity_eq hN) _, e₁.left_inv hN u]
  right_inv := fun hN w => by
    dsimp
    rw [e₁.right_inv (Family.adm_cast e₂.invHom.parity_eq hN) _, e₂.right_inv hN w]

/-! ## 5. Binary Fusion (M_a x_f M_b) -/

section BinFusion
variable {R : Type} {cr : CRing R} {β : R} (A B : Family cr β)

structure BinGen (N : Nat) : Type where
  Na : Nat
  Nb : Nat
  hNa : A.adm Na
  hNb : B.adm Nb
  diag : L cr β N (Na + Nb)
  u : A.Obj Na
  v : B.Obj Nb

inductive BinRel (N : Nat) : ModExpr R (BinGen A B N) → ModExpr R (BinGen A B N) → Prop where
  | lin_diag_add {Na Nb} (hNa : A.adm Na) (hNb : B.adm Nb)
      (d1 d2 : L cr β N (Na + Nb)) (u : A.Obj Na) (v : B.Obj Nb) :
      BinRel N
        (.of ⟨Na, Nb, hNa, hNb, (L.rmod N (Na + Nb)).add d1 d2, u, v⟩)
        (.add (.of ⟨Na, Nb, hNa, hNb, d1, u, v⟩) (.of ⟨Na, Nb, hNa, hNb, d2, u, v⟩))
  | lin_diag_smul {Na Nb} (hNa : A.adm Na) (hNb : B.adm Nb)
      (r : R) (d1 : L cr β N (Na + Nb)) (u : A.Obj Na) (v : B.Obj Nb) :
      BinRel N
        (.of ⟨Na, Nb, hNa, hNb, (L.rmod N (Na + Nb)).smul r d1, u, v⟩)
        (.smul r (.of ⟨Na, Nb, hNa, hNb, d1, u, v⟩))
  | lin_u_add {Na Nb} (hNa : A.adm Na) (hNb : B.adm Nb)
      (d1 : L cr β N (Na + Nb)) (u₁ u₂ : A.Obj Na) (v : B.Obj Nb) :
      BinRel N
        (.of ⟨Na, Nb, hNa, hNb, d1, (A.rmod Na).add u₁ u₂, v⟩)
        (.add (.of ⟨Na, Nb, hNa, hNb, d1, u₁, v⟩) (.of ⟨Na, Nb, hNa, hNb, d1, u₂, v⟩))
  | lin_u_smul {Na Nb} (hNa : A.adm Na) (hNb : B.adm Nb)
      (r : R) (d1 : L cr β N (Na + Nb)) (u : A.Obj Na) (v : B.Obj Nb) :
      BinRel N
        (.of ⟨Na, Nb, hNa, hNb, d1, (A.rmod Na).smul r u, v⟩)
        (.smul r (.of ⟨Na, Nb, hNa, hNb, d1, u, v⟩))
  | lin_v_add {Na Nb} (hNa : A.adm Na) (hNb : B.adm Nb)
      (d1 : L cr β N (Na + Nb)) (u : A.Obj Na) (v₁ v₂ : B.Obj Nb) :
      BinRel N
        (.of ⟨Na, Nb, hNa, hNb, d1, u, (B.rmod Nb).add v₁ v₂⟩)
        (.add (.of ⟨Na, Nb, hNa, hNb, d1, u, v₁⟩) (.of ⟨Na, Nb, hNa, hNb, d1, u, v₂⟩))
  | lin_v_smul {Na Nb} (hNa : A.adm Na) (hNb : B.adm Nb)
      (r : R) (d1 : L cr β N (Na + Nb)) (u : A.Obj Na) (v : B.Obj Nb) :
      BinRel N
        (.of ⟨Na, Nb, hNa, hNb, d1, u, (B.rmod Nb).smul r v⟩)
        (.smul r (.of ⟨Na, Nb, hNa, hNb, d1, u, v⟩))
  -- (3.4a): c_j . (u otimes v) = (c_j u otimes v), 1 <= j <= Na - 1 (so Na = na + 2, 1 <= j <= na + 1)
  | rel_a {na Nb} (hNa : A.adm (na + 2)) (hNa' : A.adm na) (hNb : B.adm Nb)
      (j : Nat) (hj1 : 1 ≤ j) (hj : j ≤ na + 1)
      (d1 : L cr β N (na + Nb)) (u : A.Obj (na + 2)) (v : B.Obj Nb) :
      BinRel N
        (.of ⟨na + 2, Nb, hNa, hNb, L.comp d1 (L.castRight (by omega) (L.c (na + Nb) j (by omega))), u, v⟩)
        (.of ⟨na, Nb, hNa', hNb, d1, A.act (L.c na j (by omega)) u, v⟩)
  -- (3.4b): c_{j+Na} . (u otimes v) = (u otimes c_j v), 1 <= j <= Nb - 1 (so Nb = nb + 2, 1 <= j <= nb + 1)
  | rel_b {Na nb} (hNa : A.adm Na) (hNb : B.adm (nb + 2)) (hNb' : B.adm nb)
      (j : Nat) (hj1 : 1 ≤ j) (hj : j ≤ nb + 1)
      (d1 : L cr β N (Na + nb)) (u : A.Obj Na) (v : B.Obj (nb + 2)) :
      BinRel N
        (.of ⟨Na, nb + 2, hNa, hNb, L.comp d1 (L.c (Na + nb) (j + Na) (by omega)), u, v⟩)
        (.of ⟨Na, nb, hNa, hNb', d1, u, B.act (L.c nb j (by omega)) v⟩)
  -- (3.4c): cdag_j . (u otimes v) = (cdag_j u otimes v), 1 <= j <= Na + 1
  | rel_c {Na Nb} (hNa : A.adm Na) (hNa' : A.adm (Na + 2)) (hNb : B.adm Nb)
      (j : Nat) (hj1 : 1 ≤ j) (hj : j ≤ Na + 1)
      (d1 : L cr β N (Na + 2 + Nb)) (u : A.Obj Na) (v : B.Obj Nb) :
      BinRel N
        (.of ⟨Na, Nb, hNa, hNb, L.comp d1 (L.castLeft (by omega) (L.cdag (Na + Nb) j (by omega))), u, v⟩)
        (.of ⟨Na + 2, Nb, hNa', hNb, d1, A.act (L.cdag Na j (by omega)) u, v⟩)
  -- (3.4d): cdag_{j+Na} . (u otimes v) = (u otimes cdag_j v), 1 <= j <= Nb + 1
  | rel_d {Na Nb} (hNa : A.adm Na) (hNb : B.adm Nb) (hNb' : B.adm (Nb + 2))
      (j : Nat) (hj1 : 1 ≤ j) (hj : j ≤ Nb + 1)
      (d1 : L cr β N (Na + (Nb + 2))) (u : A.Obj Na) (v : B.Obj Nb) :
      BinRel N
        (.of ⟨Na, Nb, hNa, hNb, L.comp d1 (L.castLeft (by omega) (L.cdag (Na + Nb) (j + Na) (by omega))), u, v⟩)
        (.of ⟨Na, Nb + 2, hNa, hNb', d1, u, B.act (L.cdag Nb j (by omega)) v⟩)
  -- (3.4e): Omega . (u otimes v) = c_Na . (Omega u otimes cdag_0 v), Na > 0 (Na = na + 1)
  | rel_e {na Nb} (hNa : A.adm (na + 1)) (hNb : B.adm Nb) (hNb' : B.adm (Nb + 2))
      (d1 : L cr β N (na + 1 + Nb)) (u : A.Obj (na + 1)) (v : B.Obj Nb) :
      BinRel N
        (.of ⟨na + 1, Nb, hNa, hNb, L.comp d1 (L.om (na + 1 + Nb)), u, v⟩)
        (.of ⟨na + 1, Nb + 2, hNa, hNb',
          L.comp d1 (L.c (na + 1 + Nb) (na + 1) (by omega)),
          A.act (L.om (na + 1)) u, B.act (L.cdag Nb 0 (by omega)) v⟩)

abbrev BinObj (N : Nat) : Type := QuotMod cr (BinGen A B N) (BinRel A B N)

def binOf {N : Nat} (g : BinGen A B N) : BinObj A B N := QuotMod.of g

-- Left action of L(N', N) on BinObj A B N
private def binActGen {N' N : Nat} (dp : L cr β N' N) (g : BinGen A B N) : BinObj A B N' :=
  binOf A B ⟨g.Na, g.Nb, g.hNa, g.hNb, L.comp dp g.diag, g.u, g.v⟩

private def binActMap {N' N : Nat} (dp : L cr β N' N) :
    RLinMap (QuotMod.rmod (cr := cr) (α := BinGen A B N) (rel := BinRel A B N))
            (QuotMod.rmod (cr := cr) (α := BinGen A B N') (rel := BinRel A B N')) :=
  QuotMod.lift QuotMod.rmod (binActGen A B dp) (by
    intro x y hrel
    cases hrel with
    | lin_diag_add hNa hNb d1 d2 u v =>
      change binOf A B ⟨_, _, hNa, hNb, L.comp dp ((L.rmod N _).add d1 d2), u, v⟩ = _
      rw [L.comp_add_right]
      exact QuotMod.sound (BinRel.lin_diag_add hNa hNb _ _ u v)
    | lin_diag_smul hNa hNb r d1 u v =>
      change binOf A B ⟨_, _, hNa, hNb, L.comp dp ((L.rmod N _).smul r d1), u, v⟩ = _
      rw [L.comp_smul_right]
      exact QuotMod.sound (BinRel.lin_diag_smul hNa hNb r _ u v)
    | lin_u_add hNa hNb d1 u₁ u₂ v =>
      exact QuotMod.sound (BinRel.lin_u_add hNa hNb (L.comp dp d1) u₁ u₂ v)
    | lin_u_smul hNa hNb r d1 u v =>
      exact QuotMod.sound (BinRel.lin_u_smul hNa hNb r (L.comp dp d1) u v)
    | lin_v_add hNa hNb d1 u v₁ v₂ =>
      exact QuotMod.sound (BinRel.lin_v_add hNa hNb (L.comp dp d1) u v₁ v₂)
    | lin_v_smul hNa hNb r d1 u v =>
      exact QuotMod.sound (BinRel.lin_v_smul hNa hNb r (L.comp dp d1) u v)
    | rel_a hNa hNa' hNb j hj1 hj d1 u v =>
      dsimp only [QuotMod.evalExpr, binActGen]
      rw [← L.comp_assoc]
      exact QuotMod.sound (BinRel.rel_a hNa hNa' hNb j hj1 hj (L.comp dp d1) u v)
    | rel_b hNa hNb hNb' j hj1 hj d1 u v =>
      dsimp only [QuotMod.evalExpr, binActGen]
      rw [← L.comp_assoc]
      exact QuotMod.sound (BinRel.rel_b hNa hNb hNb' j hj1 hj (L.comp dp d1) u v)
    | rel_c hNa hNa' hNb j hj1 hj d1 u v =>
      dsimp only [QuotMod.evalExpr, binActGen]
      rw [← L.comp_assoc]
      exact QuotMod.sound (BinRel.rel_c hNa hNa' hNb j hj1 hj (L.comp dp d1) u v)
    | rel_d hNa hNb hNb' j hj1 hj d1 u v =>
      dsimp only [QuotMod.evalExpr, binActGen]
      rw [← L.comp_assoc]
      exact QuotMod.sound (BinRel.rel_d hNa hNb hNb' j hj1 hj (L.comp dp d1) u v)
    | rel_e hNa hNb hNb' d1 u v =>
      dsimp only [QuotMod.evalExpr, binActGen]
      rw [← L.comp_assoc, ← L.comp_assoc]
      exact QuotMod.sound (BinRel.rel_e hNa hNb hNb' (L.comp dp d1) u v))

def binFusion : Family cr β where
  parity := xor A.parity B.parity
  Obj := BinObj A B
  rmod _ := QuotMod.rmod
  act dp x := (binActMap A B dp).toFun x
  act_add_left {N' N} d1 d2 := QuotMod.ext_of QuotMod.rmod (φ := {
      toFun := fun x => (binActMap A B ((L.rmod N' N).add d1 d2)).toFun x
      map_add := (binActMap A B _).map_add
      map_smul := (binActMap A B _).map_smul
    }) (ψ := {
      toFun := fun x => QuotMod.rmod.add ((binActMap A B d1).toFun x) ((binActMap A B d2).toFun x)
      map_add := fun x y => by
        rw [(binActMap A B d1).map_add, (binActMap A B d2).map_add]
        rw [QuotMod.rmod.add_assoc, ← QuotMod.rmod.add_assoc ((binActMap A B d1).toFun y), QuotMod.rmod.add_comm ((binActMap A B d1).toFun y), QuotMod.rmod.add_assoc, ← QuotMod.rmod.add_assoc]
      map_smul := fun r x => by rw [(binActMap A B d1).map_smul, (binActMap A B d2).map_smul, QuotMod.rmod.smul_add]
    }) (fun g => by
      change binOf A B ⟨g.Na, g.Nb, g.hNa, g.hNb, L.comp ((L.rmod N' N).add d1 d2) g.diag, g.u, g.v⟩ = _
      rw [L.comp_add_left]
      exact QuotMod.sound (BinRel.lin_diag_add g.hNa g.hNb _ _ g.u g.v))
  act_smul_left {N' N} r d1 := QuotMod.ext_of QuotMod.rmod (φ := {
      toFun := fun x => (binActMap A B ((L.rmod N' N).smul r d1)).toFun x
      map_add := (binActMap A B _).map_add
      map_smul := (binActMap A B _).map_smul
    }) (ψ := {
      toFun := fun x => QuotMod.rmod.smul r ((binActMap A B d1).toFun x)
      map_add := fun x y => by rw [(binActMap A B d1).map_add, QuotMod.rmod.smul_add]
      map_smul := fun s x => by rw [(binActMap A B d1).map_smul, ← QuotMod.rmod.mul_smul, cr.mul_comm, QuotMod.rmod.mul_smul]
    }) (fun g => by
      change binOf A B ⟨g.Na, g.Nb, g.hNa, g.hNb, L.comp ((L.rmod N' N).smul r d1) g.diag, g.u, g.v⟩ = _
      rw [L.comp_smul_left]
      exact QuotMod.sound (BinRel.lin_diag_smul g.hNa g.hNb r _ g.u g.v))
  act_add_right dp := (binActMap A B dp).map_add
  act_smul_right r dp := (binActMap A B dp).map_smul r
  act_id {N} := QuotMod.ext_of QuotMod.rmod (φ := binActMap A B (L.id N))
    (ψ := { toFun := fun x => x, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl })
    (fun g => by
      change binOf A B ⟨g.Na, g.Nb, g.hNa, g.hNb, L.comp (L.id N) g.diag, g.u, g.v⟩ = binOf A B g
      rw [L.id_comp])
  act_comp {N'' N' N} d2 d1 := QuotMod.ext_of QuotMod.rmod
    (φ := binActMap A B (L.comp d2 d1))
    (ψ := {
      toFun := fun x => (binActMap A B d2).toFun ((binActMap A B d1).toFun x)
      map_add := fun x y => by rw [(binActMap A B d1).map_add, (binActMap A B d2).map_add]
      map_smul := fun r x => by rw [(binActMap A B d1).map_smul, (binActMap A B d2).map_smul] })
    (fun g => by
      change binOf A B ⟨g.Na, g.Nb, g.hNa, g.hNb, L.comp (L.comp d2 d1) g.diag, g.u, g.v⟩ =
             binOf A B ⟨g.Na, g.Nb, g.hNa, g.hNb, L.comp d2 (L.comp d1 g.diag), g.u, g.v⟩
      rw [L.comp_assoc])

-- Functoriality of binFusion on homomorphisms and isomorphisms
section BinFunctor
variable {A A' B B' : Family cr β}

private def binMapAt (fA : FamilyHom A A') (fB : FamilyHom B B') (N : Nat) :
    RLinMap (QuotMod.rmod (cr := cr) (α := BinGen A B N) (rel := BinRel A B N))
            (QuotMod.rmod (cr := cr) (α := BinGen A' B' N) (rel := BinRel A' B' N)) :=
  QuotMod.lift QuotMod.rmod
    (fun g => binOf A' B' ⟨g.Na, g.Nb, Family.adm_cast fA.parity_eq g.hNa, Family.adm_cast fB.parity_eq g.hNb,
      g.diag, (fA.map g.hNa).toFun g.u, (fB.map g.hNb).toFun g.v⟩)
    (by
      intro x y hrel
      cases hrel with
      | lin_diag_add hNa hNb d1 d2 u v =>
        exact QuotMod.sound (BinRel.lin_diag_add _ _ d1 d2 _ _)
      | lin_diag_smul hNa hNb r d1 u v =>
        exact QuotMod.sound (BinRel.lin_diag_smul _ _ r d1 _ _)
      | lin_u_add hNa hNb d1 u1 u2 v =>
        dsimp only [QuotMod.evalExpr]
        rw [(fA.map hNa).map_add]
        exact QuotMod.sound (BinRel.lin_u_add _ _ d1 _ _ _)
      | lin_u_smul hNa hNb r d1 u v =>
        dsimp only [QuotMod.evalExpr]
        rw [(fA.map hNa).map_smul]
        exact QuotMod.sound (BinRel.lin_u_smul _ _ r d1 _ _)
      | lin_v_add hNa hNb d1 u v1 v2 =>
        dsimp only [QuotMod.evalExpr]
        rw [(fB.map hNb).map_add]
        exact QuotMod.sound (BinRel.lin_v_add _ _ d1 _ _ _)
      | lin_v_smul hNa hNb r d1 u v =>
        dsimp only [QuotMod.evalExpr]
        rw [(fB.map hNb).map_smul]
        exact QuotMod.sound (BinRel.lin_v_smul _ _ r d1 _ _)
      | rel_a hNa hNa' hNb j hj1 hj d1 u v =>
        dsimp only [QuotMod.evalExpr]
        rw [fA.map_act hNa' hNa _ u]
        exact QuotMod.sound (BinRel.rel_a _ _ _ j hj1 hj d1 _ _)
      | rel_b hNa hNb hNb' j hj1 hj d1 u v =>
        dsimp only [QuotMod.evalExpr]
        rw [fB.map_act hNb' hNb _ v]
        exact QuotMod.sound (BinRel.rel_b _ _ _ j hj1 hj d1 _ _)
      | rel_c hNa hNa' hNb j hj1 hj d1 u v =>
        dsimp only [QuotMod.evalExpr]
        rw [fA.map_act hNa' hNa _ u]
        exact QuotMod.sound (BinRel.rel_c _ _ _ j hj1 hj d1 _ _)
      | rel_d hNa hNb hNb' j hj1 hj d1 u v =>
        dsimp only [QuotMod.evalExpr]
        rw [fB.map_act hNb' hNb _ v]
        exact QuotMod.sound (BinRel.rel_d _ _ _ j hj1 hj d1 _ _)
      | rel_e hNa hNb hNb' d1 u v =>
        dsimp only [QuotMod.evalExpr]
        rw [fA.map_act hNa hNa _ u, fB.map_act hNb' hNb _ v]
        exact QuotMod.sound (BinRel.rel_e _ _ _ d1 _ _))

def binMap (fA : FamilyHom A A') (fB : FamilyHom B B') :
    FamilyHom (binFusion A B) (binFusion A' B') where
  parity_eq := by simp [binFusion, fA.parity_eq, fB.parity_eq]
  map {N} _ := binMapAt fA fB N
  map_act {N' N} _ _ dp := QuotMod.ext_of QuotMod.rmod
    (φ := RLinMap.comp (binMapAt fA fB N') (binActMap A B dp))
    (ψ := RLinMap.comp (binActMap A' B' dp) (binMapAt fA fB N))
    (fun g => rfl)

def binIso (eA : FamilyIso A A') (eB : FamilyIso B B') :
    FamilyIso (binFusion A B) (binFusion A' B') where
  toHom := binMap eA.toHom eB.toHom
  invHom := binMap eA.invHom eB.invHom
  left_inv {N} _ := QuotMod.ext_of QuotMod.rmod
    (φ := RLinMap.comp (binMapAt eA.invHom eB.invHom N) (binMapAt eA.toHom eB.toHom N))
    (ψ := { toFun := fun x => x, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl })
    (fun g => by
      change binOf A B ⟨g.Na, g.Nb, _, _, g.diag, _, _⟩ = binOf A B g
      rw [eA.left_inv g.hNa g.u, eB.left_inv g.hNb g.v])
  right_inv {N} _ := QuotMod.ext_of QuotMod.rmod
    (φ := RLinMap.comp (binMapAt eA.toHom eB.toHom N) (binMapAt eA.invHom eB.invHom N))
    (ψ := { toFun := fun x => x, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl })
    (fun g => by
      change binOf A' B' ⟨g.Na, g.Nb, _, _, g.diag, _, _⟩ = binOf A' B' g
      rw [eA.right_inv g.hNa g.u, eB.right_inv g.hNb g.v])

end BinFunctor

-- Derived pull-out lemmas in binFusion A B for c_0, cdag_0, and arbitrary Words!
section BinPull
variable (A B : Family cr β)

theorem bin_rel_a {N na Nb : Nat} (hNa : A.adm (na + 2)) (hNa' : A.adm na) (hNb : B.adm Nb)
    (j : Nat) (hj1 : 1 ≤ j) (hj : j ≤ na + 1)
    (d1 : L cr β N (na + Nb)) (u : A.Obj (na + 2)) (v : B.Obj Nb) :
    binOf A B ⟨na + 2, Nb, hNa, hNb, L.comp d1 (L.castRight (by omega) (L.c (na + Nb) j (by omega))), u, v⟩ =
    binOf A B ⟨na, Nb, hNa', hNb, d1, A.act (L.c na j (by omega)) u, v⟩ :=
  QuotMod.sound (BinRel.rel_a hNa hNa' hNb j hj1 hj d1 u v)

theorem bin_rel_c {N Na Nb : Nat} (hNa : A.adm Na) (hNa' : A.adm (Na + 2)) (hNb : B.adm Nb)
    (j : Nat) (hj1 : 1 ≤ j) (hj : j ≤ Na + 1)
    (d1 : L cr β N (Na + 2 + Nb)) (u : A.Obj Na) (v : B.Obj Nb) :
    binOf A B ⟨Na, Nb, hNa, hNb, L.comp d1 (L.castLeft (by omega) (L.cdag (Na + Nb) j (by omega))), u, v⟩ =
    binOf A B ⟨Na + 2, Nb, hNa', hNb, d1, A.act (L.cdag Na j (by omega)) u, v⟩ :=
  QuotMod.sound (BinRel.rel_c hNa hNa' hNb j hj1 hj d1 u v)

theorem bin_rel_e {N na Nb : Nat} (hNa : A.adm (na + 1)) (hNb : B.adm Nb) (hNb' : B.adm (Nb + 2))
    (d1 : L cr β N (na + 1 + Nb)) (u : A.Obj (na + 1)) (v : B.Obj Nb) :
    binOf A B ⟨na + 1, Nb, hNa, hNb, L.comp d1 (L.om (na + 1 + Nb)), u, v⟩ =
    binOf A B ⟨na + 1, Nb + 2, hNa, hNb',
      L.comp d1 (L.c (na + 1 + Nb) (na + 1) (by omega)),
      A.act (L.om (na + 1)) u, B.act (L.cdag Nb 0 (by omega)) v⟩ :=
  QuotMod.sound (BinRel.rel_e hNa hNb hNb' d1 u v)

theorem bin_rel_e_pos {N Na Nb : Nat} (hpos : 0 < Na) (hNa : A.adm Na) (hNb : B.adm Nb) (hNb' : B.adm (Nb + 2))
    (d1 : L cr β N (Na + Nb)) (u : A.Obj Na) (v : B.Obj Nb) :
    binOf A B ⟨Na, Nb, hNa, hNb, L.comp d1 (L.om (Na + Nb)), u, v⟩ =
    binOf A B ⟨Na, Nb + 2, hNa, hNb',
      L.comp d1 (L.c (Na + Nb) Na (by omega)),
      A.act (L.om Na) u, B.act (L.cdag Nb 0 (by omega)) v⟩ := by
  cases Na with
  | zero => omega
  | succ na => exact bin_rel_e A B hNa hNb hNb' d1 u v

theorem bin_c0 {N na Nb : Nat} (hNa : A.adm na) (hNa2 : A.adm (na + 2)) (hNb : B.adm Nb) (hNb2 : B.adm (Nb + 2))
    (d1 : L cr β N (na + Nb)) (u : A.Obj (na + 2)) (v : B.Obj Nb) :
    binOf A B ⟨na, Nb, hNa, hNb, d1, A.act (L.c na 0 (by omega)) u, v⟩ =
    binOf A B ⟨na + 2, Nb + 2, hNa2, hNb2,
      L.comp d1 (L.comp (L.c (na + Nb) 0 (by omega)) (L.castRight (by omega) (L.c (na + Nb + 2) (na + 2) (by omega)))),
      u, B.act (L.cdag Nb 0 (by omega)) v⟩ := by
  have h1 : A.act (L.c na 0 (by omega)) u = A.act (L.c na 1 (by omega)) (A.act (L.omInv (na + 2)) u) := by
    rw [← A.act_comp, L.c1_omInv]
  rw [h1, ← bin_rel_a A B hNa2 hNa hNb 1 (by omega) (by omega) d1 (A.act (L.omInv (na + 2)) u) v]
  have hc : (L.castRight (by omega : na + Nb + 2 = na + 2 + Nb) (L.c (na + Nb) 1 (by omega)) : L cr β (na + Nb) (na + 2 + Nb)) =
            L.comp (L.c (na + Nb) 0 (by omega)) (L.castRight (by omega) (L.om (na + Nb + 2))) := by
    rw [L.comp_castRight, L.c0_om]
  rw [hc, ← L.comp_assoc]
  have he := bin_rel_e_pos A B (Na := na + 2) (Nb := Nb) (by omega) hNa2 hNb hNb2
    (L.castRight (by omega) (L.comp d1 (L.c (na + Nb) 0 (by omega)))) (A.act (L.omInv (na + 2)) u) v
  have hcast1 : (L.comp (L.castRight (by omega : na + Nb + 2 = na + 2 + Nb) (L.comp d1 (L.c (na + Nb) 0 (by omega)))) (L.om (na + 2 + Nb)) : L cr β N (na + 2 + Nb)) =
                L.comp (L.comp d1 (L.c (na + Nb) 0 (by omega))) (L.castRight (by omega) (L.om (na + Nb + 2))) := by
    rw [L.comp_castMiddle, L.om_congr (by omega : na + 2 + Nb = na + Nb + 2), L.comp_castRight]
  rw [hcast1] at he
  rw [he]
  have hom_cancel : A.act (L.om (na + 2)) (A.act (L.omInv (na + 2)) u) = u := by
    rw [← A.act_comp, L.om_omInv (na + 2) (by omega), A.act_id]
  rw [hom_cancel]
  have hcast2 : (L.comp (L.castRight (by omega : na + Nb + 2 = na + 2 + Nb) (L.comp d1 (L.c (na + Nb) 0 (by omega))))
                  (L.c (na + 2 + Nb) (na + 2) (by omega)) : L cr β N (na + 2 + (Nb + 2))) =
                L.comp d1 (L.comp (L.c (na + Nb) 0 (by omega))
                  (L.castRight (by omega : na + Nb + 4 = na + 2 + (Nb + 2)) (L.c (na + Nb + 2) (na + 2) (by omega)))) := by
    rw [L.comp_castMiddle, ← L.c_congr (by omega : na + Nb + 2 = na + 2 + Nb) (by omega), L.castLeft_castLeft, L.castLeft_rfl, L.comp_assoc]
  rw [hcast2]

theorem bin_cdag0 {N Na Nb : Nat} (hNa : A.adm Na) (hNa2 : A.adm (Na + 2)) (hNb : B.adm Nb) (hNb2 : B.adm (Nb + 2))
    (d1 : L cr β N (Na + 2 + Nb)) (u : A.Obj Na) (v : B.Obj Nb) :
    binOf A B ⟨Na + 2, Nb, hNa2, hNb, d1, A.act (L.cdag Na 0 (by omega)) u, v⟩ =
    binOf A B ⟨Na, Nb + 2, hNa, hNb2,
      L.comp d1 (L.castRight (by omega : Na + 2 + Nb = Na + (Nb + 2)) (L.omInv (Na + 2 + Nb))),
      u, B.act (L.cdag Nb 0 (by omega)) v⟩ := by
  have hom : binOf A B ⟨Na + 2, Nb, hNa2, hNb,
      L.comp (L.comp d1 (L.omInv (Na + 2 + Nb))) (L.om (Na + 2 + Nb)),
      A.act (L.cdag Na 0 (by omega)) u, v⟩ =
      binOf A B ⟨Na + 2, Nb, hNa2, hNb, d1, A.act (L.cdag Na 0 (by omega)) u, v⟩ := by
    rw [L.comp_assoc, L.omInv_om (Na + 2 + Nb) (by omega), L.comp_id]
  rw [← hom]
  rw [bin_rel_e_pos A B (Na := Na + 2) (Nb := Nb) (by omega) hNa2 hNb hNb2 _ _ _]
  have hom_cdag : A.act (L.om (Na + 2)) (A.act (L.cdag Na 0 (by omega)) u) = A.act (L.cdag Na (Na + 1) (by omega)) u := by
    rw [← A.act_comp, L.om_cdag0_eq_cdag_last]
  rw [hom_cdag]
  rw [← bin_rel_c A B hNa hNa2 hNb2 (Na + 1) (by omega) (by omega) _ u _]
  rw [L.comp_assoc]
  rw [L.c_comp_castLeft_cdag_adj (X := Na + (Nb + 2)) (Y := Na + 2 + Nb) (j := Na + 1) (by omega) (by omega) (by omega)]
  rw [L.comp_castLeft_id, L.comp_castRight]

end BinPull

section RhoDef
variable {R : Type} {cr : CRing R} {β : R}

@[reducible] def rGen {N' N : Nat} : Gen N' N → Nat
  | .c _ 0 _ => 1
  | .c _ (_ + 1) _ => 0
  | .cdag _ 0 _ => 1
  | .cdag _ (_ + 1) _ => 0

def rWord : {N' N : Nat} → Word N' N → Nat
  | _, _, .nil _ => 0
  | _, _, .cons g w => rGen g + rWord w

def rhoGen : {N' N : Nat} → (g : Gen N' N) → (Ntail : Nat) →
    L cr β (N' + Ntail) (N + Ntail + L.twoMul (rGen g))
  | _, _, .c n 0 _, Ntail =>
    L.comp (L.c (n + Ntail) 0 (by omega)) (L.castRight (by dsimp [rGen, L.twoMul]; omega) (L.c (n + Ntail + 2) (n + 2) (by omega)))
  | _, _, .c n (j + 1) hj, Ntail =>
    L.castRight (by dsimp [rGen, L.twoMul]; omega) (L.c (n + Ntail) (j + 1) (by omega))
  | _, _, .cdag n 0 _, Ntail =>
    L.castRight (by dsimp [rGen, L.twoMul]; omega) (L.omInv (n + 2 + Ntail))
  | _, _, .cdag n (j + 1) hj, Ntail =>
    L.castLeft (by omega) (L.cdag (n + Ntail) (j + 1) (by omega))

def rhoWord : {N' N : Nat} → (w : Word N' N) → (Ntail : Nat) →
    L cr β (N' + Ntail) (N + Ntail + L.twoMul (rWord w))
  | _, _, .nil N, Ntail => L.id (N + Ntail)
  | _, _, .cons g w, Ntail =>
    L.comp (rhoGen g Ntail)
      (L.castLeft (by omega) (L.castRight (by
        have h0 : rWord (.cons g w) = rGen g + rWord w := rfl
        have h1 := L.twoMul_eq (rWord w)
        have h2 := L.twoMul_eq (rGen g)
        have h3 := L.twoMul_eq (rWord (.cons g w))
        omega) (rhoWord w (Ntail + L.twoMul (rGen g)))))

theorem cdag_comp_castLeft {A B M : Nat} (h : A = B) (x : L cr β A M) :
    L.comp (L.cdag B 0 (by omega)) (L.castLeft h x) =
    L.castLeft (by omega : A + 2 = B + 2) (L.comp (L.cdag A 0 (by omega)) x) := by
  subst h; rfl

theorem cdag0Pow_add (N a b : Nat) :
    L.comp (cr := cr) (β := β)
      (L.castLeft (by have := L.twoMul_eq a; have := L.twoMul_eq b; have := L.twoMul_eq (a + b); omega)
        (L.cdag0Pow (N + L.twoMul a) b))
      (L.cdag0Pow N a) =
    L.cdag0Pow N (a + b) := by
  induction b with
  | zero =>
    change L.comp (L.castLeft rfl (L.id _)) (L.cdag0Pow N a) = L.cdag0Pow N a
    rw [L.castLeft_rfl, L.id_comp]
  | succ b ih =>
    have hstep : L.cdag0Pow (cr := cr) (β := β) (N + L.twoMul a) (b + 1) =
                 L.comp (L.cdag (N + L.twoMul a + L.twoMul b) 0 (by omega)) (L.cdag0Pow (N + L.twoMul a) b) := rfl
    have hstep2 : L.cdag0Pow (cr := cr) (β := β) N (a + (b + 1)) =
                  L.comp (L.cdag (N + L.twoMul (a + b)) 0 (by omega)) (L.cdag0Pow N (a + b)) := rfl
    rw [hstep2, ← ih, hstep, L.castLeft_comp, L.comp_assoc]
    rw [L.castLeft_comp, cdag_comp_castLeft]

end RhoDef

section BinPull2
variable (A B : Family cr β)

theorem bin_pull_gen {N N'A NA Nb : Nat} (hN'A : A.adm N'A) (hNA : A.adm NA) (hNb : B.adm Nb)
    (g : Gen N'A NA) (hNb2 : B.adm (Nb + L.twoMul (rGen g)))
    (d1 : L cr β N (N'A + Nb)) (u : A.Obj NA) (v : B.Obj Nb) :
    binOf A B ⟨NA, Nb + L.twoMul (rGen g), hNA, hNb2,
      L.comp d1 (L.castRight (by have := L.twoMul_eq (rGen g); omega) (rhoGen g Nb)),
      u, B.act (L.cdag0Pow Nb (rGen g)) v⟩ =
    binOf A B ⟨N'A, Nb, hN'A, hNb, d1, A.act (L.ofGen g) u, v⟩ := by
  cases g with
  | c n j hj =>
    cases j with
    | zero =>
      dsimp only [rGen, L.twoMul] at *
      have hcd1 : L.cdag0Pow (cr := cr) (β := β) Nb 1 = L.cdag Nb 0 (by omega) := L.comp_id _
      have hrho : (L.castRight (by omega : N'A + 2 + Nb + (0 + 2) = N'A + 2 + (Nb + (0 + 2))) (rhoGen (.c N'A 0 hj) Nb) : L cr β (N'A + Nb) (N'A + 2 + (Nb + 2))) =
                  L.comp (L.c (N'A + Nb) 0 (by omega)) (L.castRight (by omega) (L.c (N'A + Nb + 2) (N'A + 2) (by omega))) := by
        change L.castRight _ (L.comp (L.c (N'A + Nb) 0 _) (L.castRight _ (L.c (N'A + Nb + 2) (N'A + 2) _))) = _
        exact (congrArg (L.castRight _) (L.comp_castRight _ _ _)).trans
          ((L.castRight_castRight _ _ _).trans (L.comp_castRight _ _ _).symm)
      rw [hcd1, hrho]
      exact (bin_c0 A B hN'A hNA hNb hNb2 d1 u v).symm
    | succ j =>
      dsimp only [rGen, L.twoMul] at *
      have hrho : (L.castRight (by omega : N'A + 2 + Nb + 0 = N'A + 2 + (Nb + 0)) (rhoGen (.c N'A (j + 1) hj) Nb) : L cr β (N'A + Nb) (N'A + 2 + Nb)) =
                  L.castRight (by omega) (L.c (N'A + Nb) (j + 1) (by omega)) := by
        change L.castRight _ (L.castRight _ (L.c (N'A + Nb) (j + 1) _)) = _
        exact L.castRight_castRight _ _ _
      have hid : B.act (L.cdag0Pow Nb 0) v = v := B.act_id v
      rw [hrho, hid]
      exact bin_rel_a A B hNA hN'A hNb (j + 1) (by omega) (by omega) d1 u v
  | cdag n j hj =>
    cases j with
    | zero =>
      dsimp only [rGen, L.twoMul] at *
      have hcd1 : L.cdag0Pow (cr := cr) (β := β) Nb 1 = L.cdag Nb 0 (by omega) := L.comp_id _
      have hrho : (L.castRight (by omega : NA + Nb + (0 + 2) = NA + (Nb + (0 + 2))) (rhoGen (.cdag NA 0 hj) Nb) : L cr β (NA + 2 + Nb) (NA + (Nb + 2))) =
                  L.castRight (by omega) (L.omInv (NA + 2 + Nb)) := by
        change L.castRight _ (L.castRight _ (L.omInv (NA + 2 + Nb))) = _
        exact L.castRight_castRight _ _ _
      rw [hcd1, hrho]
      exact (bin_cdag0 A B hNA hN'A hNb hNb2 d1 u v).symm
    | succ j =>
      dsimp only [rGen, L.twoMul] at *
      have hrho : (L.castRight (by omega : NA + Nb + 0 = NA + (Nb + 0)) (rhoGen (.cdag NA (j + 1) hj) Nb) : L cr β (NA + 2 + Nb) (NA + Nb)) =
                  L.castLeft (by omega) (L.cdag (NA + Nb) (j + 1) (by omega)) := by
        change L.castRight _ (L.castLeft _ _) = _
        rw [L.castRight_rfl]
      have hid : B.act (L.cdag0Pow Nb 0) v = v := B.act_id v
      rw [hrho, hid]
      exact bin_rel_c A B hNA hN'A hNb (j + 1) (by omega) (by omega) d1 u v

theorem binOf_castNb {N Na Nb₁ Nb₂ : Nat} (hNb_eq : Nb₁ = Nb₂)
    (hNa : A.adm Na) (hNb₁ : B.adm Nb₁) (hNb₂ : B.adm Nb₂)
    (d1 : L cr β N (Na + Nb₁)) (u : A.Obj Na) (v : B.Obj Nb₁) :
    binOf A B ⟨Na, Nb₁, hNa, hNb₁, d1, u, v⟩ =
    binOf A B ⟨Na, Nb₂, hNa, hNb₂, L.castRight (by rw [hNb_eq]) d1, u, hNb_eq ▸ v⟩ := by
  subst hNb_eq; rfl

theorem bin_pull_word {N N'A NA Nb : Nat} (hN'A : A.adm N'A) (hNA : A.adm NA) (hNb : B.adm Nb)
    (w : Word N'A NA) (hNbw : B.adm (Nb + L.twoMul (rWord w)))
    (d1 : L cr β N (N'A + Nb)) (u : A.Obj NA) (v : B.Obj Nb) :
    binOf A B ⟨NA, Nb + L.twoMul (rWord w), hNA, hNbw,
      L.comp d1 (L.castRight (by have := L.twoMul_eq (rWord w); omega) (rhoWord w Nb)),
      u, B.act (L.cdag0Pow Nb (rWord w)) v⟩ =
    binOf A B ⟨N'A, Nb, hN'A, hNb, d1, A.act (L.ofWord w) u, v⟩ := by
  induction w generalizing N Nb with
  | nil K =>
    change binOf A B ⟨K, Nb, hNA, hNb, L.comp d1 (L.id (K + Nb)), u, B.act (L.id Nb) v⟩ =
           binOf A B ⟨K, Nb, hN'A, hNb, d1, A.act (L.id K) u, v⟩
    rw [L.comp_id, B.act_id, A.act_id]
  | @cons A0 B0 C0 g w ih =>
    have hM : A.adm B0 := Family.adm_ofGen A hN'A g
    have hNbg : B.adm (Nb + L.twoMul (rGen g)) := by
      cases g with
      | c _ j _ => cases j with
        | zero => exact B.adm_add2 hNb
        | succ _ => simpa [rGen, L.twoMul] using hNb
      | cdag _ j _ => cases j with
        | zero => exact B.adm_add2 hNb
        | succ _ => simpa [rGen, L.twoMul] using hNb
    have htm_rw : Nb + L.twoMul (rGen g) + L.twoMul (rWord w) = Nb + L.twoMul (rGen g + rWord w) := by
      have h1 := L.twoMul_eq (rGen g); have h2 := L.twoMul_eq (rWord w); have h3 := L.twoMul_eq (rGen g + rWord w); omega
    have hNbw' : B.adm (Nb + L.twoMul (rGen g) + L.twoMul (rWord w)) := htm_rw ▸ hNbw
    have ih' := ih (Nb := Nb + L.twoMul (rGen g)) hM hNA hNbg hNbw'
      (L.comp d1 (L.castRight (by have := L.twoMul_eq (rGen g); omega) (rhoGen g Nb)))
      u (B.act (L.cdag0Pow Nb (rGen g)) v)
    have hcast := binOf_castNb A B htm_rw hNA hNbw' hNbw
      (L.comp (L.comp d1 (L.castRight (by have := L.twoMul_eq (rGen g); omega) (rhoGen g Nb)))
        (L.castRight (by have := L.twoMul_eq (rWord w); omega) (rhoWord w (Nb + L.twoMul (rGen g)))))
      u (B.act (L.cdag0Pow (Nb + L.twoMul (rGen g)) (rWord w)) (B.act (L.cdag0Pow Nb (rGen g)) v))
    have hcdag : htm_rw ▸ B.act (L.cdag0Pow (Nb + L.twoMul (rGen g)) (rWord w)) (B.act (L.cdag0Pow Nb (rGen g)) v) =
        B.act (L.cdag0Pow Nb (rGen g + rWord w)) v := by
      rw [← B.act_castLeft htm_rw, ← B.act_comp, cdag0Pow_add]
    have hdiag : ∀ (hcr : C0 + (Nb + L.twoMul (rGen g) + L.twoMul (rWord w)) = C0 + (Nb + L.twoMul (rGen g + rWord w))),
        (L.castRight hcr
          (L.comp (L.comp d1 (L.castRight (by have := L.twoMul_eq (rGen g); omega) (rhoGen g Nb)))
            (L.castRight (by have := L.twoMul_eq (rWord w); omega) (rhoWord w (Nb + L.twoMul (rGen g))))) :
          L cr β N (C0 + (Nb + L.twoMul (rGen g + rWord w)))) =
        L.comp d1 (L.castRight (by dsimp [rWord]; have := L.twoMul_eq (rGen g + rWord w); omega : C0 + Nb + L.twoMul (rWord (.cons g w)) = C0 + (Nb + L.twoMul (rGen g + rWord w))) (rhoWord (.cons g w) Nb)) := by
      intro hcr
      change _ = L.comp d1 (L.castRight _ (L.comp (rhoGen g Nb) (L.castLeft _ (L.castRight _ (rhoWord w (Nb + L.twoMul (rGen g)))))))
      rw [L.comp_castRight, L.comp_assoc, L.castRight_castRight, ← L.comp_castRight]
      congr 1
      rw [L.comp_castMiddle]
      exact ((((congrArg (L.castRight _) (congrArg ((rhoGen g Nb).comp) (L.castLeft_castRight _ _ _))).trans
        (congrArg (L.castRight _) (L.comp_castRight _ _ _))).trans
        (L.castRight_castRight _ _ _))).symm
    have hLHS : binOf A B ⟨C0, Nb + L.twoMul (rWord (.cons g w)), hNA, hNbw,
        L.comp d1 (L.castRight (by have := L.twoMul_eq (rWord (.cons g w)); omega) (rhoWord (.cons g w) Nb)),
        u, B.act (L.cdag0Pow Nb (rWord (.cons g w))) v⟩ =
      binOf A B ⟨C0, Nb + L.twoMul (rGen g) + L.twoMul (rWord w), hNA, hNbw',
        L.comp (L.comp d1 (L.castRight (by have := L.twoMul_eq (rGen g); omega) (rhoGen g Nb)))
          (L.castRight (by have := L.twoMul_eq (rWord w); omega) (rhoWord w (Nb + L.twoMul (rGen g)))),
        u, B.act (L.cdag0Pow (Nb + L.twoMul (rGen g)) (rWord w)) (B.act (L.cdag0Pow Nb (rGen g)) v)⟩ := by
      have heq1 : binOf A B ⟨C0, Nb + L.twoMul (rWord (.cons g w)), hNA, hNbw,
          L.comp d1 (L.castRight (by have := L.twoMul_eq (rWord (.cons g w)); omega) (rhoWord (.cons g w) Nb)),
          u, B.act (L.cdag0Pow Nb (rWord (.cons g w))) v⟩ =
        binOf A B ⟨C0, Nb + L.twoMul (rGen g + rWord w), hNA, hNbw,
          L.castRight (by rw [htm_rw] : C0 + (Nb + L.twoMul (rGen g) + L.twoMul (rWord w)) = C0 + (Nb + L.twoMul (rGen g + rWord w)))
            (L.comp (L.comp d1 (L.castRight (by have := L.twoMul_eq (rGen g); omega) (rhoGen g Nb)))
              (L.castRight (by have := L.twoMul_eq (rWord w); omega) (rhoWord w (Nb + L.twoMul (rGen g))))),
          u, htm_rw ▸ B.act (L.cdag0Pow (Nb + L.twoMul (rGen g)) (rWord w)) (B.act (L.cdag0Pow Nb (rGen g)) v)⟩ := by
        change binOf A B ⟨C0, Nb + L.twoMul (rGen g + rWord w), hNA, hNbw, _, u, B.act (L.cdag0Pow Nb (rGen g + rWord w)) v⟩ = _
        rw [hcdag, hdiag]
        rfl
      exact heq1.trans hcast.symm
    have hgen := bin_pull_gen A B hN'A hM hNb g hNbg d1 (A.act (L.ofWord w) u) v
    have hofWord : A.act (L.ofWord (.cons g w)) u = A.act (L.ofGen g) (A.act (L.ofWord w) u) := by
      change A.act (L.comp (L.ofGen g) (L.ofWord w)) u = _
      exact A.act_comp _ _ _
    rw [hLHS, ih', hofWord, ← hgen]

end BinPull2

end BinFusion

section RhoProps
variable {R : Type} {cr : CRing R} {β : R}

theorem rWord_append {A B C : Nat} (w₁ : Word A B) (w₂ : Word B C) :
    rWord (Word.append w₁ w₂) = rWord w₁ + rWord w₂ := by
  induction w₁ with
  | nil _ => simp [Word.append, rWord]
  | cons g w ih =>
    change rGen g + rWord (Word.append w w₂) = (rGen g + rWord w) + rWord w₂
    rw [ih]; omega

theorem rhoWord_append {A B C : Nat} (w₁ : Word A B) (w₂ : Word B C) (Ntail : Nat) :
    rhoWord (cr := cr) (β := β) (Word.append w₁ w₂) Ntail =
    L.castRight (by
        rw [rWord_append]
        have h1 := L.twoMul_eq (rWord w₁)
        have h2 := L.twoMul_eq (rWord w₂)
        have h3 := L.twoMul_eq (rWord w₁ + rWord w₂)
        omega :
        C + (Ntail + L.twoMul (rWord w₁)) + L.twoMul (rWord w₂) =
        C + Ntail + L.twoMul (rWord (Word.append w₁ w₂)))
      (L.comp (rhoWord w₁ Ntail)
        (L.castLeft (by omega : B + (Ntail + L.twoMul (rWord w₁)) = B + Ntail + L.twoMul (rWord w₁))
          (rhoWord w₂ (Ntail + L.twoMul (rWord w₁))))) := by
  induction w₁ generalizing Ntail with
  | nil K =>
    have hsub : ∀ (T : Nat) (hT : T = Ntail),
        L.castRight (by rw [hT] : C + T + L.twoMul (rWord w₂) = C + Ntail + L.twoMul (rWord w₂))
          (L.comp (L.id (K + Ntail)) (L.castLeft (cr := cr) (β := β) (by rw [hT] : K + T = K + Ntail) (rhoWord (cr := cr) (β := β) w₂ T))) =
        rhoWord (cr := cr) (β := β) w₂ Ntail := by
      intro T hT; subst hT; rw [L.castLeft_rfl, L.id_comp, L.castRight_rfl]
    exact (hsub (Ntail + 0) (by omega)).symm
  | @cons X Y Z g w ih =>
    have htm1 := L.twoMul_eq (rGen g)
    have htm2 := L.twoMul_eq (rWord w)
    have htm3 := L.twoMul_eq (rWord w₂)
    have hrw : rWord (Word.append (.cons g w) w₂) = rGen g + rWord (Word.append w w₂) := rfl
    have hrw2 : rWord (.cons g w) = rGen g + rWord w := rfl
    have htm4 := L.twoMul_eq (rWord (Word.append w w₂))
    have htm5 := L.twoMul_eq (rWord (Word.append (.cons g w) w₂))
    have ih' := ih w₂ (Ntail + L.twoMul (rGen g))
    change L.comp (rhoGen g Ntail) (L.castLeft _ (L.castRight _ (rhoWord (Word.append w w₂) (Ntail + L.twoMul (rGen g))))) = _
    rw [ih']
    change L.comp (rhoGen g Ntail)
        (L.castLeft _ (L.castRight _ (L.castRight _ (L.comp (rhoWord w (Ntail + L.twoMul (rGen g)))
          (L.castLeft _ (rhoWord w₂ (Ntail + L.twoMul (rGen g) + L.twoMul (rWord w)))))))) =
      L.castRight _ (L.comp (L.comp (rhoGen g Ntail) (L.castLeft _ (L.castRight _ (rhoWord w (Ntail + L.twoMul (rGen g))))))
        (L.castLeft _ (rhoWord w₂ (Ntail + L.twoMul (rGen g + rWord w)))))
    have hsub : ∀ (T1 T3 M1 M2 K : Nat)
        (hT23 : T1 + L.twoMul (rWord w) = T3)
        (hM1 : M1 = Z + (T1 + L.twoMul (rWord w)))
        (hM2 : M2 = C + (T1 + L.twoMul (rWord w)) + L.twoMul (rWord w₂))
        (hK : K = M2) (hY : Y + T1 = Y + Ntail + L.twoMul (rGen g))
        (h_lhs : C + T1 + L.twoMul (rWord (Word.append w w₂)) = K)
        (h_ih : C + (T1 + L.twoMul (rWord w)) + L.twoMul (rWord w₂) = C + T1 + L.twoMul (rWord (Word.append w w₂)))
        (h_w : Z + T1 + L.twoMul (rWord w) = M1)
        (h_w2_L : Z + (T1 + L.twoMul (rWord w)) = Z + T1 + L.twoMul (rWord w))
        (h_w2_R : Z + T3 = M1)
        (h_rhs : C + T3 + L.twoMul (rWord w₂) = K),
        L.comp (rhoGen (cr := cr) (β := β) g Ntail)
          (L.castLeft hY (L.castRight h_lhs
            (L.castRight h_ih
              (L.comp (rhoWord w T1)
                (L.castLeft h_w2_L (rhoWord w₂ (T1 + L.twoMul (rWord w)))))))) =
        L.castRight h_rhs
          (L.comp
            (L.comp (rhoGen g Ntail)
              (L.castLeft hY (L.castRight h_w (rhoWord w T1))))
            (L.castLeft h_w2_R (rhoWord w₂ T3))) := by
      intro T1 T3 M1 M2 K hT23 hM1 hM2 hK hY h_lhs h_ih h_w h_w2_L h_w2_R h_rhs
      subst hT23; subst hM1; subst hM2; subst hK
      simp only [L.castLeft_rfl, L.castRight_rfl]
      rw [L.castRight_castRight, L.castRight_rfl, ← L.castLeft_comp, L.comp_assoc,
          L.castLeft_castRight, L.comp_castMiddle]
    exact hsub (Ntail + L.twoMul (rGen g)) (Ntail + L.twoMul (rGen g + rWord w))
      (Z + Ntail + L.twoMul (rGen g + rWord w))
      (C + (Ntail + L.twoMul (rGen g) + L.twoMul (rWord w)) + L.twoMul (rWord w₂))
      (C + Ntail + L.twoMul (rWord (Word.append (.cons g w) w₂)))
      (by have := L.twoMul_eq (rGen g + rWord w); omega)
      (by have := L.twoMul_eq (rGen g + rWord w); omega)
      (by omega)
      (by have heq : rWord (Word.append (.cons g w) w₂) = rGen g + rWord w + rWord w₂ := by rw [hrw, rWord_append]; omega
          rw [heq]; have := L.twoMul_eq (rGen g + rWord w + rWord w₂); have := L.twoMul_eq (rGen g + rWord w); have := L.twoMul_eq (rWord w₂); omega)
      (by omega)
      (by have heq : rWord (Word.append (.cons g w) w₂) = rGen g + rWord (Word.append w w₂) := rfl
          rw [heq]; have := L.twoMul_eq (rGen g + rWord (Word.append w w₂)); omega)
      (by rw [rWord_append]; have := L.twoMul_eq (rWord (w.append w₂)); have := L.twoMul_eq (rWord w + rWord w₂); omega)
      (by have := L.twoMul_eq (rGen g + rWord w); omega)
      (by omega)
      (by omega)
      (by have heq : rWord (Word.append (.cons g w) w₂) = rGen g + rWord w + rWord w₂ := by rw [hrw, rWord_append]; omega
          rw [heq]; have := L.twoMul_eq (rGen g + rWord w + rWord w₂); have := L.twoMul_eq (rGen g + rWord w); omega)

theorem commutation_rhoGen_c {N'A NA : Nat} (g : Gen N'A NA) (Ntail j : Nat)
    (hj1 : 1 ≤ j) (hj : j ≤ Ntail + 1) :
    L.comp (L.c (cr := cr) (β := β) (N'A + Ntail) (j + N'A) (by omega))
      (L.castLeft (by omega : N'A + (Ntail + 2) = N'A + Ntail + 2) (rhoGen g (Ntail + 2))) =
    L.castRight (by have := L.twoMul_eq (rGen g); omega :
        NA + Ntail + L.twoMul (rGen g) + 2 = NA + (Ntail + 2) + L.twoMul (rGen g))
      (L.comp (rhoGen g Ntail)
        (L.castLeft rfl
          (L.c (NA + Ntail + L.twoMul (rGen g)) (j + NA + rGen g) (by have := L.twoMul_eq (rGen g); omega)))) := by
  cases g with
  | c _ k hk =>
    cases k with
    | zero =>
      dsimp only [rhoGen, rGen, L.twoMul]
      have hsub : ∀ (A0 X Y : Nat) (hA0 : A0 = N'A + Ntail + 2)
          (hX : X = N'A + Ntail + 4) (hY : Y = N'A + Ntail + 6)
          (h1 : A0 = N'A + Ntail + 2)
          (h2 : A0 + 4 = Y)
          (h3 : X + 2 = Y)
          (h4 : N'A + Ntail + 4 = X)
          (h5 : X = X),
          L.comp (L.c (cr := cr) (β := β) (N'A + Ntail) (j + N'A) (by omega))
            (L.castLeft h1
              (L.comp (L.c A0 0 (by omega))
                (L.castRight h2 (L.c (A0 + 2) (N'A + 2) (by omega))))) =
          L.castRight h3
            (L.comp
              (L.comp (L.c (N'A + Ntail) 0 (by omega))
                (L.castRight h4 (L.c (N'A + Ntail + 2) (N'A + 2) (by omega))))
              (L.castLeft h5 (L.c X (j + (N'A + 2) + 1) (by omega)))) := by
        intro A0 X Y hA0 hX hY h1 h2 h3 h4 h5
        subst hA0; subst hX; subst hY
        simp only [L.castLeft_rfl, L.castRight_rfl]
        have hc0 := (L.c0_c (cr := cr) (β := β) (N'A + Ntail) (j + N'A + 1) (by omega) (by omega)).symm
        have hc0' : L.comp (L.c (cr := cr) (β := β) (N'A + Ntail) (j + N'A) (by omega)) (L.c (N'A + Ntail + 2) 0 (by omega)) =
            L.comp (L.c (N'A + Ntail) 0 (by omega)) (L.c (N'A + Ntail + 2) (j + N'A + 1) (by omega)) := by
          simpa using hc0
        rw [← L.comp_assoc, hc0', L.comp_assoc]
        have hge := L.c_c_ge (cr := cr) (β := β) (N'A + Ntail + 2) (j + N'A + 1) (N'A + 2) (by omega) (by omega) (by omega)
        have hge' : L.comp (L.c (cr := cr) (β := β) (N'A + Ntail + 2) (j + N'A + 1) (by omega))
            (L.c (N'A + Ntail + 4) (N'A + 2) (by omega)) =
            L.comp (L.c (N'A + Ntail + 2) (N'A + 2) (by omega)) (L.c (N'A + Ntail + 4) (j + (N'A + 2) + 1) (by omega)) := by
          simpa [Nat.add_assoc] using hge
        rw [hge', ← L.comp_assoc]
      exact hsub (N'A + (Ntail + 2)) ((N'A + 2) + Ntail + (0 + 2)) ((N'A + 2) + (Ntail + 2) + (0 + 2))
        (by omega) (by omega) (by omega) _ _ _ _ _
    | succ k =>
      dsimp only [rhoGen, rGen, L.twoMul]
      have hsub : ∀ (A0 X Y : Nat) (hA0 : A0 = N'A + Ntail + 2)
          (hX : X = N'A + Ntail + 2) (hY : Y = N'A + Ntail + 4)
          (h1 : A0 = N'A + Ntail + 2)
          (h2 : A0 + 2 = Y)
          (h3 : X + 2 = Y)
          (h4 : N'A + Ntail + 2 = X)
          (h5 : X = X),
          L.comp (L.c (cr := cr) (β := β) (N'A + Ntail) (j + N'A) (by omega))
            (L.castLeft h1 (L.castRight h2 (L.c A0 (k + 1) (by omega)))) =
          L.castRight h3
            (L.comp (L.castRight h4 (L.c (N'A + Ntail) (k + 1) (by omega)))
              (L.castLeft h5 (L.c X (j + (N'A + 2) + 0) (by omega)))) := by
        intro A0 X Y hA0 hX hY h1 h2 h3 h4 h5
        subst hA0; subst hX; subst hY
        simp only [L.castLeft_rfl, L.castRight_rfl]
        have hge := L.c_c_ge (cr := cr) (β := β) (N'A + Ntail) (j + N'A) (k + 1) (by omega) (by omega) (by omega)
        simpa [Nat.add_assoc] using hge
      exact hsub (N'A + (Ntail + 2)) (N'A + 2 + Ntail + 0) (N'A + 2 + (Ntail + 2) + 0)
        (by omega) (by omega) (by omega) _ _ _ _ _
  | cdag _ k hk =>
    cases k with
    | zero =>
      dsimp only [rhoGen, rGen, L.twoMul]
      have hsub : ∀ (S T U V : Nat)
          (hS : S = NA + Ntail + 2) (hT : T = NA + Ntail + 4)
          (hU : U = NA + Ntail + 2) (hV : V = NA + Ntail + 4)
          (h1 : T = S + 2) (h2 : T = V) (h3 : U + 2 = V) (h4 : S = U) (h5 : U = U),
          L.comp (L.c (cr := cr) (β := β) S (j + NA + 2) (by omega))
            (L.castLeft h1 (L.castRight h2 (L.omInv T))) =
          L.castRight h3
            (L.comp (L.castRight h4 (L.omInv S))
              (L.castLeft h5 (L.c U (j + NA + 1) (by omega)))) := by
        intro S T U V hS hT hU hV h1 h2 h3 h4 h5
        subst hS; subst hT; subst hU; subst hV
        simp only [L.castLeft_rfl, L.castRight_rfl]
        by_cases hjt : j ≤ Ntail
        · have hres := L.c_j1_omInv (cr := cr) (β := β) (NA + Ntail + 1) (j + NA + 1) (by omega) (by omega)
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres
        · have hj_eq : j = Ntail + 1 := by omega
          subst hj_eq
          have hres := L.c_last_om_eq (cr := cr) (β := β) (NA + Ntail + 1)
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres
      exact hsub (NA + 2 + Ntail) (NA + 2 + (Ntail + 2)) (NA + Ntail + (0 + 2)) (NA + (Ntail + 2) + (0 + 2))
        (by omega) (by omega) (by omega) (by omega) _ _ _ _ _
    | succ k =>
      dsimp only [rhoGen, rGen, L.twoMul]
      have hsub : ∀ (S T U V : Nat)
          (hS : S = NA + Ntail + 2) (hT : T = NA + Ntail + 4)
          (hU : U = NA + Ntail) (hV : V = NA + Ntail + 2)
          (h1 : V + 2 = S + 2) (h2 : V + 2 = V + 2) (h3 : U + 2 = V) (h4 : U + 2 = S) (h5 : U = U),
          L.comp (L.c (cr := cr) (β := β) S (j + NA + 2) (by omega))
            (L.castLeft h1 (L.castLeft h2 (L.cdag V (k + 1) (by omega)))) =
          L.castRight h3
            (L.comp (L.castLeft h4 (L.cdag U (k + 1) (by omega)))
              (L.castLeft h5 (L.c U (j + NA + 0) (by omega)))) := by
        intro S T U V hS hT hU hV h1 h2 h3 h4 h5
        subst hS; subst hT; subst hU; subst hV
        simp only [L.castLeft_rfl, L.castRight_rfl]
        have hge := L.c_cdag_ge (cr := cr) (β := β) (NA + Ntail) (j + NA + 2) (k + 1) (by omega) (by omega) (by omega)
        simpa using hge
      exact hsub (NA + 2 + Ntail) (NA + 2 + (Ntail + 2)) (NA + Ntail + 0) (NA + (Ntail + 2) + 0)
        (by omega) (by omega) (by omega) (by omega) _ rfl _ _ _

theorem commutation_rhoGen_cdag {N'A NA : Nat} (g : Gen N'A NA) (Ntail j : Nat)
    (hj1 : 1 ≤ j) (hj : j ≤ Ntail + 1) :
    L.comp (rhoGen (cr := cr) (β := β) g (Ntail + 2))
      (L.castLeft (by have := L.twoMul_eq (rGen g); omega :
          NA + Ntail + L.twoMul (rGen g) + 2 = NA + (Ntail + 2) + L.twoMul (rGen g))
        (L.cdag (NA + Ntail + L.twoMul (rGen g)) (j + NA + rGen g) (by have := L.twoMul_eq (rGen g); omega))) =
    L.castRight rfl
      (L.comp (L.cdag (N'A + Ntail) (j + N'A) (by omega))
        (L.castLeft (by omega : N'A + Ntail = N'A + Ntail) (rhoGen g Ntail))) := by
  cases g with
  | c _ k hk =>
    cases k with
    | zero =>
      dsimp only [rhoGen, rGen, L.twoMul]
      have hsub : ∀ (A0 X Y : Nat) (hA0 : A0 = N'A + Ntail + 2)
          (hX : X = N'A + Ntail + 4) (hY : Y = N'A + Ntail + 6)
          (h0 : N'A + Ntail + 2 = A0)
          (h1 : A0 + 4 = Y) (h2 : X + 2 = Y) (h3 : N'A + Ntail = N'A + Ntail)
          (h4 : X = X) (h5 : N'A + Ntail + 4 = X),
          L.comp (L.comp (L.c (cr := cr) (β := β) A0 0 (by omega))
              (L.castRight h1 (L.c (A0 + 2) (N'A + 2) (by omega))))
            (L.castLeft h2 (L.cdag X (j + (N'A + 2) + 1) (by omega))) =
          L.castRight h4
            (L.castLeft h0 (L.comp (L.cdag (N'A + Ntail) (j + N'A) (by omega))
              (L.castLeft h3
                (L.comp (L.c (N'A + Ntail) 0 (by omega))
                  (L.castRight h5 (L.c (N'A + Ntail + 2) (N'A + 2) (by omega))))))) := by
        intro A0 X Y hA0 hX hY h0 h1 h2 h3 h4 h5
        subst hA0; subst hX; subst hY
        simp only [L.castLeft_rfl, L.castRight_rfl]
        rw [L.comp_assoc]
        have hle := L.c_cdag_le (cr := cr) (β := β) (N'A + Ntail + 2) (N'A + 2) (j + N'A + 1 + 2) (by omega) (by omega) (by omega)
        have hle' : L.comp (L.c (cr := cr) (β := β) (N'A + Ntail + 4) (N'A + 2) (by omega))
            (L.cdag (N'A + Ntail + 4) (j + (N'A + 2) + 1) (by omega)) =
            L.comp (L.cdag (N'A + Ntail + 2) (j + N'A + 1) (by omega)) (L.c (N'A + Ntail + 2) (N'A + 2) (by omega)) := by
          rw [L.cdag_idx_congr (by omega : j + N'A + 1 + 2 - 2 = j + N'A + 1) _ (by omega)] at hle
          simpa [Nat.add_assoc] using hle
        rw [hle', ← L.comp_assoc]
        have hc0 := L.c0_cdag_mid (cr := cr) (β := β) (N'A + Ntail) (j + N'A + 1) (by omega) (by omega)
        simpa [Nat.add_assoc, L.comp_assoc] using congrArg (fun z => L.comp z (L.c (N'A + Ntail + 2) (N'A + 2) (by omega))) hc0
      exact hsub (N'A + (Ntail + 2)) (N'A + 2 + Ntail + (0 + 2)) (N'A + 2 + (Ntail + 2) + (0 + 2))
        (by omega) (by omega) (by omega) rfl _ _ _ _ _
    | succ k =>
      dsimp only [rhoGen, rGen, L.twoMul]
      have hsub : ∀ (A0 X Y : Nat) (hA0 : A0 = N'A + Ntail + 2)
          (hX : X = N'A + Ntail + 2) (hY : Y = N'A + Ntail + 4)
          (h0 : N'A + Ntail + 2 = A0)
          (h1 : A0 + 2 = Y) (h2 : X + 2 = Y) (h3 : X = X) (h4 : N'A + Ntail = N'A + Ntail)
          (h5 : N'A + Ntail + 2 = X),
          L.comp (L.castRight (cr := cr) (β := β) h1 (L.c A0 (k + 1) (by omega)))
            (L.castLeft h2 (L.cdag X (j + (N'A + 2) + 0) (by omega))) =
          L.castRight h3
            (L.castLeft h0 (L.comp (L.cdag (N'A + Ntail) (j + N'A) (by omega))
              (L.castLeft h4 (L.castRight h5 (L.c (N'A + Ntail) (k + 1) (by omega)))))) := by
        intro A0 X Y hA0 hX hY h0 h1 h2 h3 h4 h5
        subst hA0; subst hX; subst hY
        simp only [L.castLeft_rfl, L.castRight_rfl]
        have hle := L.c_cdag_le (cr := cr) (β := β) (N'A + Ntail) (k + 1) (j + N'A + 2) (by omega) (by omega) (by omega)
        rw [L.cdag_idx_congr (by omega : j + N'A + 2 - 2 = j + N'A)] at hle
        simpa [Nat.add_assoc] using hle
      exact hsub (N'A + (Ntail + 2)) (N'A + 2 + Ntail + 0) (N'A + 2 + (Ntail + 2) + 0)
        (by omega) (by omega) (by omega) rfl _ _ _ _ _
  | cdag _ k hk =>
    cases k with
    | zero =>
      dsimp only [rhoGen, rGen, L.twoMul]
      have hsub : ∀ (S T U V : Nat)
          (hS : S = NA + Ntail + 2) (hT : T = NA + Ntail + 4)
          (hU : U = NA + Ntail + 2) (hV : V = NA + Ntail + 4)
          (h1 : T = V) (h2 : U + 2 = V) (h3 : U = U) (h4 : S = S) (h5 : S = U) (h6 : S + 2 = T),
          L.comp (L.castRight (cr := cr) (β := β) h1 (L.omInv T))
            (L.castLeft h2 (L.cdag U (j + NA + 1) (by omega))) =
          L.castRight h3
            (L.castLeft h6 (L.comp (L.cdag S (j + NA + 2) (by omega))
              (L.castLeft h4 (L.castRight h5 (L.omInv S))))) := by
        intro S T U V hS hT hU hV h1 h2 h3 h4 h5 h6
        subst hS; subst hT; subst hU; subst hV
        simp only [L.castLeft_rfl, L.castRight_rfl]
        have hres := L.omInv_cdag_j (cr := cr) (β := β) (NA + Ntail + 1) (j + NA + 1) (by omega) (by omega)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres
      exact hsub (NA + 2 + Ntail) (NA + 2 + (Ntail + 2)) (NA + Ntail + (0 + 2)) (NA + (Ntail + 2) + (0 + 2))
        (by omega) (by omega) (by omega) (by omega) _ _ _ _ _ rfl
    | succ k =>
      dsimp only [rhoGen, rGen, L.twoMul]
      have hsub : ∀ (S T U V : Nat)
          (hS : S = NA + Ntail + 2) (hT : T = NA + Ntail + 4)
          (hU : U = NA + Ntail) (hV : V = NA + Ntail + 2)
          (h1 : V + 2 = T) (h2 : U + 2 = V) (h3 : U = U) (h4 : U + 2 = S) (h6 : S + 2 = T),
          L.comp (L.castLeft (cr := cr) (β := β) h1 (L.cdag V (k + 1) (by omega)))
            (L.castLeft h2 (L.cdag U (j + NA + 0) (by omega))) =
          L.castRight h3
            (L.castLeft h6 (L.comp (L.cdag S (j + NA + 2) (by omega))
              (L.castLeft h4 (L.cdag U (k + 1) (by omega))))) := by
        intro S T U V hS hT hU hV h1 h2 h3 h4 h6
        subst hS; subst hT; subst hU; subst hV
        simp only [L.castLeft_rfl, L.castRight_rfl]
        have hle := L.cdag_cdag_le (cr := cr) (β := β) (NA + Ntail) (k + 1) (j + NA) (by omega) (by omega) (by omega)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hle
      exact hsub (NA + 2 + Ntail) (NA + 2 + (Ntail + 2)) (NA + Ntail + 0) (NA + (Ntail + 2) + 0)
        (by omega) (by omega) (by omega) (by omega) _ _ _ _ rfl

private theorem rhoWord_congr {R : Type} {cr : CRing R} {β : R}
    {N' N T₁ T₂ : Nat} (w : Word N' N) (h : T₁ = T₂) :
    rhoWord (cr := cr) (β := β) w T₁ =
    L.castLeft (by rw [h]) (L.castRight (by rw [h]) (rhoWord w T₂)) := by
  subst h; rfl

private theorem c_cast_bridge {R : Type} {cr : CRing R} {β : R}
    {N M j : Nat} (h : N = M) (hj : j < M + 2) :
    L.castLeft h.symm (L.c (cr := cr) (β := β) M j hj) =
    L.castRight (by omega : N + 2 = M + 2) (L.c N j (by omega)) := by
  subst h; rfl

private theorem cdag_cast_bridge {R : Type} {cr : CRing R} {β : R}
    {N M j : Nat} (h : N = M) (hj : j < N + 2) :
    L.castLeft (by omega : N + 2 = M + 2) (L.cdag (cr := cr) (β := β) N j hj) =
    L.castRight h.symm (L.cdag M j (by omega)) := by
  subst h; rfl

theorem commutation_rho_c {N'A NA : Nat} (w : Word N'A NA) (Ntail j : Nat)
    (hj1 : 1 ≤ j) (hj : j ≤ Ntail + 1) :
    L.comp (L.c (cr := cr) (β := β) (N'A + Ntail) (j + N'A) (by omega))
      (L.castLeft (by omega : N'A + (Ntail + 2) = N'A + Ntail + 2) (rhoWord w (Ntail + 2))) =
    L.castRight (by have := L.twoMul_eq (rWord w); omega :
        NA + Ntail + L.twoMul (rWord w) + 2 = NA + (Ntail + 2) + L.twoMul (rWord w))
      (L.comp (rhoWord w Ntail)
        (L.castLeft rfl
          (L.c (NA + Ntail + L.twoMul (rWord w)) (j + NA + rWord w) (by have := L.twoMul_eq (rWord w); omega)))) := by
  induction w generalizing Ntail j with
  | nil K =>
    dsimp only [rhoWord, rWord, L.twoMul]
    have hsub : ∀ (T : Nat) (hT : T = K + Ntail + 2)
        (h1 : T = K + Ntail + 2) (h2 : K + Ntail + 2 = T) (h3 : K + Ntail + 0 = K + Ntail + 0),
        L.comp (L.c (cr := cr) (β := β) (K + Ntail) (j + K) (by omega)) (L.castLeft h1 (L.id T)) =
        L.castRight h2 (L.comp (L.id (K + Ntail)) (L.castLeft h3 (L.c (K + Ntail + 0) (j + K + 0) (by omega)))) := by
      intro T hT h1 h2 h3
      subst hT
      simp only [L.castLeft_rfl, L.castRight_rfl, L.comp_id, L.id_comp]
      rfl
    exact hsub (K + (Ntail + 2)) (by omega) _ _ rfl
  | @cons A0 B0 C0 g w ih =>
    have htm1 := L.twoMul_eq (rGen g)
    have htm2 := L.twoMul_eq (rWord w)
    have hrw : rWord (.cons g w) = rGen g + rWord w := rfl
    have htm3 := L.twoMul_eq (rGen g + rWord w)
    have htm4 := L.twoMul_eq (rWord (.cons g w))
    have ih' := ih (Ntail + L.twoMul (rGen g)) (j + rGen g) (by omega) (by omega)
    have hg := commutation_rhoGen_c (cr := cr) (β := β) g Ntail j hj1 hj
    dsimp only [rhoWord]
    rw [rhoWord_congr (cr := cr) (β := β) w (by omega : Ntail + 2 + L.twoMul (rGen g) = Ntail + L.twoMul (rGen g) + 2)]
    rw [L.castLeft_castRight, L.castLeft_castLeft, L.castLeft_castRight, L.castRight_castRight, L.castRight_castLeft]
    rw [← L.castLeft_comp, ← L.comp_assoc, hg]
    rw [L.comp_castMiddle, L.comp_assoc, L.castLeft_rfl, L.castLeft_castLeft]
    rw [L.c_idx_congr (N := B0 + Ntail + L.twoMul (rGen g)) (by omega : j + B0 + rGen g = (j + rGen g) + B0) (by omega) (by omega)]
    rw [← L.c_congr (cr := cr) (β := β) (N := B0 + (Ntail + L.twoMul (rGen g))) (M := B0 + Ntail + L.twoMul (rGen g))
      (j := (j + rGen g) + B0) (by omega) (by omega)]
    rw [L.castLeft_comp, L.comp_castMiddle, L.castLeft_castLeft, L.castLeft_castRight, L.comp_castRight]
    rw [ih', L.castRight_castRight, L.castLeft_castRight, L.comp_castRight]
    rw [← L.castLeft_comp, ← L.comp_assoc]
    have hRHS : L.castRight (by rw [hrw]; have := L.twoMul_eq (rWord w); omega :
          C0 + Ntail + L.twoMul (rWord (.cons g w)) + 2 = C0 + (Ntail + 2) + L.twoMul (rWord (.cons g w)))
        (L.comp (L.comp (rhoGen (cr := cr) (β := β) g Ntail)
            (L.castLeft (by omega : B0 + (Ntail + L.twoMul (rGen g)) = B0 + Ntail + L.twoMul (rGen g))
              (L.castRight (by rw [hrw]; omega :
                  C0 + (Ntail + L.twoMul (rGen g)) + L.twoMul (rWord w) = C0 + Ntail + L.twoMul (rWord (.cons g w)))
                (rhoWord w (Ntail + L.twoMul (rGen g))))))
          (L.castLeft rfl
            (L.c (C0 + Ntail + L.twoMul (rWord (.cons g w))) (j + C0 + rWord (.cons g w)) (by rw [hrw]; omega)))) =
      L.castRight (by rw [hrw]; omega :
          C0 + (Ntail + L.twoMul (rGen g)) + L.twoMul (rWord w) + 2 = C0 + (Ntail + 2) + L.twoMul (rWord (.cons g w)))
        (L.comp (L.comp (rhoGen g Ntail)
            (L.castLeft (by omega : B0 + (Ntail + L.twoMul (rGen g)) = B0 + Ntail + L.twoMul (rGen g))
              (rhoWord w (Ntail + L.twoMul (rGen g)))))
          (L.castLeft rfl
            (L.c (C0 + (Ntail + L.twoMul (rGen g)) + L.twoMul (rWord w))
              ((j + rGen g) + C0 + rWord w) (by omega)))) := by
      rw [L.castLeft_castRight (by omega) (by rw [hrw]; omega)]
      rw [L.comp_castRight, L.comp_castMiddle (by rw [hrw]; omega), L.castLeft_rfl]
      rw [L.c_idx_congr (by rw [hrw]; omega : j + C0 + rWord (.cons g w) = (j + rGen g) + C0 + rWord w) (by rw [hrw]; omega) (by omega)]
      rw [c_cast_bridge (cr := cr) (β := β) (by rw [hrw]; omega :
        C0 + (Ntail + L.twoMul (rGen g)) + L.twoMul (rWord w) = C0 + Ntail + L.twoMul (rWord (.cons g w))) _]
      rw [L.comp_castRight, L.castRight_castRight, L.castLeft_rfl]
    exact hRHS.symm

theorem commutation_rho_cdag {N'A NA : Nat} (w : Word N'A NA) (Ntail j : Nat)
    (hj1 : 1 ≤ j) (hj : j ≤ Ntail + 1) :
    L.comp (rhoWord (cr := cr) (β := β) w (Ntail + 2))
      (L.castLeft (by have := L.twoMul_eq (rWord w); omega :
          NA + Ntail + L.twoMul (rWord w) + 2 = NA + (Ntail + 2) + L.twoMul (rWord w))
        (L.cdag (NA + Ntail + L.twoMul (rWord w)) (j + NA + rWord w) (by have := L.twoMul_eq (rWord w); omega))) =
    L.castRight rfl
      (L.comp (L.cdag (N'A + Ntail) (j + N'A) (by omega))
        (L.castLeft rfl (rhoWord w Ntail))) := by
  induction w generalizing Ntail j with
  | nil K =>
    dsimp only [rhoWord, rWord, L.twoMul]
    have hsub : ∀ (T : Nat) (hT : T = K + Ntail + 2)
        (h1 : K + Ntail + 0 + 2 = T) (h2 : K + Ntail + 0 = K + Ntail + 0)
        (h3 : K + Ntail = K + Ntail) (h4 : K + Ntail + 2 = T),
        L.comp (L.id (cr := cr) (β := β) T) (L.castLeft h1 (L.cdag (K + Ntail + 0) (j + K + 0) (by omega))) =
        L.castRight h2 (L.castLeft h4 (L.comp (L.cdag (K + Ntail) (j + K) (by omega)) (L.castLeft h3 (L.id (K + Ntail))))) := by
      intro T hT h1 h2 h3 h4
      subst hT
      simp only [L.castLeft_rfl, L.castRight_rfl, L.comp_id, L.id_comp]
      rfl
    exact hsub (K + (Ntail + 2)) (by omega) _ rfl rfl rfl
  | @cons A0 B0 C0 g w ih =>
    have htm1 := L.twoMul_eq (rGen g)
    have htm2 := L.twoMul_eq (rWord w)
    have hrw : rWord (.cons g w) = rGen g + rWord w := rfl
    have htm3 := L.twoMul_eq (rGen g + rWord w)
    have htm4 := L.twoMul_eq (rWord (.cons g w))
    have ih' := ih (Ntail + L.twoMul (rGen g)) (j + rGen g) (by omega) (by omega)
    simp only [L.castLeft_rfl, L.castRight_rfl] at ih'
    have hg := commutation_rhoGen_cdag (cr := cr) (β := β) g Ntail j hj1 hj
    simp only [L.castLeft_rfl, L.castRight_rfl] at hg
    dsimp only [rhoWord]
    rw [rhoWord_congr (cr := cr) (β := β) w (by omega : Ntail + 2 + L.twoMul (rGen g) = Ntail + L.twoMul (rGen g) + 2)]
    rw [L.castLeft_castRight, L.castLeft_castLeft, L.castLeft_castRight, L.castRight_castRight, L.castRight_castLeft]
    rw [L.comp_assoc, L.castLeft_comp, L.comp_castMiddle, L.castLeft_castLeft]
    rw [L.cdag_idx_congr (N := C0 + Ntail + L.twoMul (rWord (.cons g w)))
      (by rw [hrw]; omega : j + C0 + rWord (.cons g w) = (j + rGen g) + C0 + rWord w)
      (by rw [hrw]; omega) (by omega)]
    rw [← L.cdag_congr (cr := cr) (β := β)
      (N := C0 + (Ntail + L.twoMul (rGen g)) + L.twoMul (rWord w))
      (M := C0 + Ntail + L.twoMul (rWord (.cons g w)))
      (j := (j + rGen g) + C0 + rWord w) (by rw [hrw]; omega) (by omega)]
    rw [L.castLeft_castLeft, L.castLeft_castRight, L.comp_castRight]
    rw [ih', L.castLeft_castRight, L.comp_castRight, ← L.castLeft_comp, ← L.comp_assoc]
    rw [L.cdag_idx_congr (N := B0 + (Ntail + L.twoMul (rGen g)))
      (by omega : (j + rGen g) + B0 = j + B0 + rGen g) (by omega) (by omega)]
    rw [← L.cdag_congr (cr := cr) (β := β)
      (N := B0 + Ntail + L.twoMul (rGen g)) (M := B0 + (Ntail + L.twoMul (rGen g)))
      (j := j + B0 + rGen g) (by omega) (by omega)]
    rw [L.castLeft_castLeft, L.castLeft_castRight, L.comp_castRight]
    rw [hg, L.comp_castMiddle, L.comp_assoc]
    have hRHS : L.castRight (rfl : C0 + Ntail + L.twoMul (rWord (.cons g w)) = C0 + Ntail + L.twoMul (rWord (.cons g w)))
        (L.comp (L.cdag (cr := cr) (β := β) (A0 + Ntail) (j + A0) (by omega))
          (L.castLeft rfl
            (L.comp (rhoGen g Ntail)
              (L.castLeft (by omega : B0 + (Ntail + L.twoMul (rGen g)) = B0 + Ntail + L.twoMul (rGen g))
                (L.castRight (by rw [hrw]; omega :
                    C0 + (Ntail + L.twoMul (rGen g)) + L.twoMul (rWord w) = C0 + Ntail + L.twoMul (rWord (.cons g w)))
                  (rhoWord w (Ntail + L.twoMul (rGen g)))))))) =
      L.castRight (by rw [hrw]; omega :
          C0 + (Ntail + L.twoMul (rGen g)) + L.twoMul (rWord w) = C0 + Ntail + L.twoMul (rWord (.cons g w)))
        (L.comp (L.cdag (A0 + Ntail) (j + A0) (by omega))
          (L.comp (rhoGen g Ntail)
            (L.castLeft (by omega : B0 + (Ntail + L.twoMul (rGen g)) = B0 + Ntail + L.twoMul (rGen g))
              (rhoWord w (Ntail + L.twoMul (rGen g)))))) := by
      rw [L.castLeft_rfl, L.castLeft_castRight (by omega) (by rw [hrw]; omega)]
      rw [L.comp_castRight, L.comp_castRight, L.castRight_castRight]
    exact hRHS.symm

private theorem castLeft_castRight_id {X Y : Nat} (h : X = Y) :
    L.castLeft h (L.castRight h (L.id (cr := cr) (β := β) X)) = L.id Y := by
  subst h; rfl

theorem rhoWord_w2 {A B C : Nat} (g₁ : Gen A B) (g₂ : Gen B C) (Ntail : Nat) :
    rhoWord (cr := cr) (β := β) (w2 g₁ g₂) Ntail =
    L.castRight (by
        have hr : rWord (w2 g₁ g₂) = rGen g₁ + rGen g₂ := by simp [w2, rWord]
        rw [hr]; have := L.twoMul_eq (rGen g₁); have := L.twoMul_eq (rGen g₂); have := L.twoMul_eq (rGen g₁ + rGen g₂); omega :
        C + (Ntail + L.twoMul (rGen g₁)) + L.twoMul (rGen g₂) = C + Ntail + L.twoMul (rWord (w2 g₁ g₂)))
      (L.comp (rhoGen g₁ Ntail)
        (L.castLeft (by omega : B + (Ntail + L.twoMul (rGen g₁)) = B + Ntail + L.twoMul (rGen g₁))
          (rhoGen g₂ (Ntail + L.twoMul (rGen g₁))))) := by
  have hr : rWord (w2 g₁ g₂) = rGen g₁ + rGen g₂ := by simp [w2, rWord]
  have h1 := L.twoMul_eq (rGen g₁)
  have h2 := L.twoMul_eq (rGen g₂)
  have h3 := L.twoMul_eq (rGen g₁ + rGen g₂)
  dsimp only [w2, rhoWord]
  have hsub : ∀ (T1 K2 : Nat) (hT1 : T1 = Ntail + L.twoMul (rGen g₁))
      (hK2 : C + T1 + L.twoMul (rGen g₂) = K2)
      (h2 : C + (T1 + L.twoMul (rGen g₂)) + 0 = C + T1 + L.twoMul (rGen g₂))
      (h3 : C + T1 + L.twoMul (rGen g₂) = K2) (h4 : B + T1 = B + Ntail + L.twoMul (rGen g₁))
      (h5 : C + T1 + L.twoMul (rGen g₂) = K2),
      L.comp (rhoGen (cr := cr) (β := β) g₁ Ntail)
        (L.castLeft h4 (L.castRight h3
          (L.comp (rhoGen (cr := cr) (β := β) g₂ T1)
            (L.castLeft h2
              (L.castRight h2 (L.id (C + (T1 + L.twoMul (rGen g₂)) + 0))))))) =
      L.castRight h5
        (L.comp (rhoGen g₁ Ntail) (L.castLeft h4 (rhoGen (cr := cr) (β := β) g₂ T1))) := by
    intro T1 K2 hT1 hK2 h2 h3 h4 h5
    subst hT1; subst hK2
    rw [castLeft_castRight_id, L.comp_id]
    simp only [L.castRight_rfl]
  exact hsub (Ntail + L.twoMul (rGen g₁))
    (C + Ntail + L.twoMul (rWord (w2 g₁ g₂)))
    rfl (by rw [hr]; omega) (by omega) _ _ _

theorem rhoWord_25h_0 (n Ntail : Nat) :
    rhoWord (cr := cr) (β := β) (w2 (.c n 0 (by omega)) (.cdag n 0 (by omega))) Ntail =
    L.castRight (by dsimp [w2, rWord, rGen, L.twoMul] :
        n + Ntail + 4 = n + Ntail + L.twoMul (rWord (w2 (.c n 0 (by omega)) (.cdag n 0 (by omega)))))
      (L.comp (L.c (n + Ntail) (n + Ntail + 1) (by omega)) (L.c (n + Ntail + 2) (n + 1) (by omega))) := by
  rw [rhoWord_w2]
  dsimp only [rhoGen, rGen, L.twoMul]
  have hsub : ∀ (A0 B0 K1 K2 : Nat)
      (hA0 : A0 = n + Ntail + 4) (hB0 : B0 = n + Ntail + 2)
      (hK1 : K1 = n + Ntail + 4) (hK2 : K2 = n + Ntail + 4)
      (h1 : n + Ntail + 2 + 2 = B0 + 2) (h2 : A0 = B0 + 2)
      (h3 : A0 = K1) (h4 : K1 = K2) (h5 : n + Ntail + 4 = K2),
      L.castRight h4
        (L.comp
          (L.comp (L.c (cr := cr) (β := β) (n + Ntail) 0 (by omega)) (L.castRight h1 (L.c (n + Ntail + 2) (n + 2) (by omega))))
          (L.castLeft h2 (L.castRight h3 (L.omInv (cr := cr) (β := β) A0)))) =
      L.castRight h5
        (L.comp (L.c (n + Ntail) (n + Ntail + 1) (by omega)) (L.c (n + Ntail + 2) (n + 1) (by omega))) := by
    intro A0 B0 K1 K2 hA0 hB0 hK1 hK2 h1 h2 h3 h4 h5
    subst hA0; subst hB0; subst hK1; subst hK2
    simp only [L.castLeft_rfl, L.castRight_rfl]
    rw [L.comp_assoc]
    have hc := L.c_j1_omInv (cr := cr) (β := β) (n + Ntail + 1) (n + 1) (by omega) (by omega)
    have hc' : L.comp (L.c (cr := cr) (β := β) (n + Ntail + 2) (n + 2) (by omega)) (L.omInv (n + Ntail + 4)) =
               L.comp (L.omInv (n + Ntail + 2)) (L.c (n + Ntail + 2) (n + 1) (by omega)) := by
      simpa [Nat.add_assoc] using hc
    rw [hc', ← L.comp_assoc, L.c0_omInv (n + Ntail)]
  exact hsub (n + 2 + (Ntail + (0 + 2))) (n + 2 + Ntail + (0 + 2) - 2)
    (n + (Ntail + (0 + 2)) + (0 + 2)) (n + Ntail + L.twoMul (rWord (w2 (.c n 0 (by omega)) (.cdag n 0 (by omega)))))
    (by omega) (by omega) (by omega) (by dsimp [w2, rWord, rGen, L.twoMul]) (by omega) _ _ _ _

theorem rhoWord_w2_c1_cdag0 (n : Nat) (hn : 1 ≤ n) (Ntail : Nat) :
    rhoWord (cr := cr) (β := β) (w2 (.c n 1 (by omega)) (.cdag n 0 (by omega))) Ntail =
    L.castRight (by dsimp [w2, rWord, rGen, L.twoMul] :
        n + Ntail + 2 = n + Ntail + L.twoMul (rWord (w2 (.c n 1 (by omega)) (.cdag n 0 (by omega)))))
      (L.c (n + Ntail) 0 (by omega)) := by
  rw [rhoWord_w2]
  dsimp only [rhoGen, rGen, L.twoMul]
  have hsub : ∀ (A1 A2 A3 K2 : Nat)
      (hA1 : A1 = n + Ntail + 2) (hA2 : A2 = n + Ntail + 2)
      (hA3 : A3 = n + Ntail + 2) (hK2 : K2 = n + Ntail + 2)
      (h1 : n + Ntail + 2 = A1) (h2 : A2 = A1) (h3 : A2 = A3) (h4 : A3 = K2) (h5 : n + Ntail + 2 = K2),
      L.castRight h4
        (L.comp (L.castRight h1 (L.c (cr := cr) (β := β) (n + Ntail) 1 (by omega)))
          (L.castLeft h2 (L.castRight h3 (L.omInv A2)))) =
      L.castRight h5 (L.c (n + Ntail) 0 (by omega)) := by
    intro A1 A2 A3 K2 hA1 hA2 hA3 hK2 h1 h2 h3 h4 h5
    subst hA1; subst hA2; subst hA3; subst hK2
    simp only [L.castLeft_rfl, L.castRight_rfl]
    exact L.c1_omInv (n + Ntail)
  exact hsub (n + 2 + Ntail + 0) (n + 2 + (Ntail + 0)) (n + (Ntail + 0) + 2)
    (n + Ntail + L.twoMul (rWord (w2 (.c n 1 (by omega)) (.cdag n 0 (by omega)))))
    (by omega) (by omega) (by omega) (by dsimp [w2, rWord, rGen, L.twoMul])
    _ _ _ _ _

theorem rhoWord_w2_c0_cdag1 (n : Nat) (hn : 1 ≤ n) (Ntail : Nat) :
    rhoWord (cr := cr) (β := β) (w2 (.c n 0 (by omega)) (.cdag n 1 (by omega))) Ntail =
    L.castRight (by dsimp [w2, rWord, rGen, L.twoMul] :
        n + Ntail + 2 = n + Ntail + L.twoMul (rWord (w2 (.c n 0 (by omega)) (.cdag n 1 (by omega)))))
      (L.comp (L.omInv (n + Ntail)) (L.c (n + Ntail) n (by omega))) := by
  rw [rhoWord_w2]
  dsimp only [rhoGen, rGen, L.twoMul]
  have hsub : ∀ (A1 A2 A3 K2 : Nat)
      (hA1 : A1 = n + Ntail + 4) (hA2 : A2 = n + Ntail + 4)
      (hA3 : A3 = n + Ntail + 2) (hK2 : K2 = n + Ntail + 2)
      (h1 : n + Ntail + 4 = A1) (h2 : A2 = A1) (h3 : A3 + 2 = A2) (h4 : A3 = K2) (h5 : n + Ntail + 2 = K2),
      L.castRight h4
        (L.comp
          (L.comp (L.c (cr := cr) (β := β) (n + Ntail) 0 (by omega)) (L.castRight h1 (L.c (n + Ntail + 2) (n + 2) (by omega))))
          (L.castLeft h2 (L.castLeft h3 (L.cdag A3 1 (by omega))))) =
      L.castRight h5 (L.comp (L.omInv (n + Ntail)) (L.c (n + Ntail) n (by omega))) := by
    intro A1 A2 A3 K2 hA1 hA2 hA3 hK2 h1 h2 h3 h4 h5
    subst hA1; subst hA2; subst hA3; subst hK2
    simp only [L.castLeft_rfl, L.castRight_rfl]
    let M := n + Ntail
    change L.comp (L.comp (L.c M 0 _) (L.c (M + 2) (n + 2) _)) (L.cdag (M + 2) 1 _) = _
    rw [L.comp_assoc]
    have hge : L.comp (L.c (cr := cr) (β := β) (M + 2) (n + 2) (by omega)) (L.cdag (M + 2) 1 (by omega)) =
               L.comp (L.cdag M 1 (by omega)) (L.c M n (by omega)) := by
      have h := L.c_cdag_ge (cr := cr) (β := β) M (n + 2) 1 (by omega) (by omega) (by omega)
      rw [L.c_idx_congr (by omega : n + 2 - 2 = n) _ (by omega)] at h
      exact h
    rw [hge, ← L.comp_assoc, L.c0_cdag1 M, ← L.omInv_eq_c_last_cdag0 M]
  exact hsub (n + 2 + Ntail + 2) (n + 2 + (Ntail + 2)) (n + (Ntail + 2))
    (n + Ntail + L.twoMul (rWord (w2 (.c n 0 (by omega)) (.cdag n 1 (by omega)))))
    (by omega) (by omega) (by omega) (by dsimp [w2, rWord, rGen, L.twoMul])
    _ _ _ _ _

theorem rhoWord_25i_1 (n : Nat) (hn : 1 ≤ n) (Ntail : Nat) :
    rhoWord (cr := cr) (β := β) (w4 (.c n 1 (by omega)) (.cdag n 0 (by omega)) (.c n 0 (by omega)) (.cdag n 1 (by omega))) Ntail =
    L.castRight (by dsimp [w4, rWord, rGen, L.twoMul] :
        n + Ntail + 4 = n + Ntail + L.twoMul (rWord (w4 (.c n 1 (by omega)) (.cdag n 0 (by omega)) (.c n 0 (by omega)) (.cdag n 1 (by omega)))))
      (L.comp (L.c (n + Ntail) n (by omega)) (L.c (n + Ntail + 2) (n + Ntail + 3) (by omega))) := by
  have hlhs : rhoWord (cr := cr) (β := β)
      (Word.append (w2 (.c n 1 (by omega)) (.cdag n 0 (by omega))) (w2 (.c n 0 (by omega)) (.cdag n 1 (by omega)))) Ntail =
      L.castRight (by simp only [w2, rWord, rGen, L.twoMul, Word.append] :
          n + Ntail + 4 = n + Ntail + L.twoMul (rWord (Word.append (w2 (.c n 1 (by omega)) (.cdag n 0 (by omega))) (w2 (.c n 0 (by omega)) (.cdag n 1 (by omega))))))
        (L.comp (L.c (n + Ntail) n (by omega)) (L.c (n + Ntail + 2) (n + Ntail + 3) (by omega))) := by
    rw [rhoWord_append, rhoWord_w2_c1_cdag0 n hn, rhoWord_w2_c0_cdag1 n hn]
    have hsub : ∀ (A1 B1 K1 K2 : Nat)
        (hB1 : B1 = n + Ntail + 2) (hA1 : A1 = n + Ntail + 2)
        (hK1 : K1 = n + Ntail + 4) (hK2 : K2 = n + Ntail + 4)
        (h1 : n + Ntail + 2 = A1) (h2 : B1 = A1)
        (h3 : B1 + 2 = K1) (h4 : K1 = K2) (h5 : n + Ntail + 4 = K2),
        L.castRight h4
          (L.comp (L.castRight h1 (L.c (cr := cr) (β := β) (n + Ntail) 0 (by omega)))
            (L.castLeft h2 (L.castRight h3 (L.comp (L.omInv B1) (L.c B1 n (by omega)))))) =
        L.castRight h5
          (L.comp (L.c (n + Ntail) n (by omega)) (L.c (n + Ntail + 2) (n + Ntail + 3) (by omega))) := by
      intro A1 B1 K1 K2 hB1 hA1 hK1 hK2 h1 h2 h3 h4 h5
      subst hB1; subst hA1; subst hK1; subst hK2
      simp only [L.castLeft_rfl, L.castRight_rfl]
      let M := n + Ntail
      rw [← L.comp_assoc, L.c0_omInv M]
      have hcge : L.comp (L.c (cr := cr) (β := β) M (M + 1) (by omega)) (L.c (M + 2) n (by omega)) =
                  L.comp (L.c M n (by omega)) (L.c (M + 2) (M + 3) (by omega)) := by
        have h := L.c_c_ge (cr := cr) (β := β) M (M + 1) n (by omega) (by omega) (by omega)
        rw [L.c_idx_congr (N := M + 2) (by omega : M + 1 + 2 = M + 3) _ (by omega)] at h
        exact h
      exact hcge
    exact hsub
      (n + Ntail + L.twoMul (rWord (w2 (.c n 1 (by omega)) (.cdag n 0 (by omega)))))
      (n + (Ntail + L.twoMul (rWord (w2 (.c n 1 (by omega)) (.cdag n 0 (by omega))))))
      (n + (Ntail + L.twoMul (rWord (w2 (.c n 1 (by omega)) (.cdag n 0 (by omega))))) +
        L.twoMul (rWord (w2 (.c n 0 (by omega)) (.cdag n 1 (by omega)))))
      (n + Ntail + L.twoMul (rWord (Word.append (w2 (.c n 1 (by omega)) (.cdag n 0 (by omega))) (w2 (.c n 0 (by omega)) (.cdag n 1 (by omega))))))
      (by dsimp [w2, rWord, rGen, L.twoMul]; omega)
      (by dsimp [w2, rWord, rGen, L.twoMul])
      (by dsimp [w2, rWord, rGen, L.twoMul]; omega)
      (by dsimp [w2, rWord, rGen, L.twoMul, Word.append])
      _ _ _ _ _
  exact hlhs

theorem rhoWord_25i_2 (n : Nat) (hn : 1 ≤ n) (Ntail : Nat) :
    rhoWord (cr := cr) (β := β) (w4 (.c n 0 (by omega)) (.cdag n 1 (by omega)) (.c n 1 (by omega)) (.cdag n 0 (by omega))) Ntail =
    L.castRight (by dsimp [w4, rWord, rGen, L.twoMul] :
        n + Ntail + 4 = n + Ntail + L.twoMul (rWord (w4 (.c n 0 (by omega)) (.cdag n 1 (by omega)) (.c n 1 (by omega)) (.cdag n 0 (by omega)))))
      (L.comp (L.omInv (n + Ntail)) (L.comp (L.c (n + Ntail) 0 (by omega)) (L.c (n + Ntail + 2) (n + 1) (by omega)))) := by
  have hlhs : rhoWord (cr := cr) (β := β)
      (Word.append (w2 (.c n 0 (by omega)) (.cdag n 1 (by omega))) (w2 (.c n 1 (by omega)) (.cdag n 0 (by omega)))) Ntail =
      L.castRight (by simp only [w2, rWord, rGen, L.twoMul, Word.append] :
          n + Ntail + 4 = n + Ntail + L.twoMul (rWord (Word.append (w2 (.c n 0 (by omega)) (.cdag n 1 (by omega))) (w2 (.c n 1 (by omega)) (.cdag n 0 (by omega))))))
        (L.comp (L.omInv (n + Ntail)) (L.comp (L.c (n + Ntail) 0 (by omega)) (L.c (n + Ntail + 2) (n + 1) (by omega)))) := by
    rw [rhoWord_append, rhoWord_w2_c0_cdag1 n hn, rhoWord_w2_c1_cdag0 n hn]
    have hsub : ∀ (A1 B1 K1 K2 : Nat)
        (hB1 : B1 = n + Ntail + 2) (hA1 : A1 = n + Ntail + 2)
        (hK1 : K1 = n + Ntail + 4) (hK2 : K2 = n + Ntail + 4)
        (h1 : n + Ntail + 2 = A1) (h2 : B1 = A1) (h3 : B1 + 2 = K1) (h4 : K1 = K2) (h5 : n + Ntail + 4 = K2),
        L.castRight h4
          (L.comp (L.castRight h1 (L.comp (L.omInv (n + Ntail)) (L.c (cr := cr) (β := β) (n + Ntail) n (by omega))))
            (L.castLeft h2 (L.castRight h3 (L.c B1 0 (by omega))))) =
        L.castRight h5
          (L.comp (L.omInv (n + Ntail)) (L.comp (L.c (n + Ntail) 0 (by omega)) (L.c (n + Ntail + 2) (n + 1) (by omega)))) := by
      intro A1 B1 K1 K2 hB1 hA1 hK1 hK2 h1 h2 h3 h4 h5
      subst hB1; subst hA1; subst hK1; subst hK2
      simp only [L.castLeft_rfl, L.castRight_rfl]
      let M := n + Ntail
      rw [L.comp_assoc (L.omInv M)]
      have hc0 := (L.c0_c (cr := cr) (β := β) M (n + 1) (by omega) (by omega)).symm
      have hc0' : L.comp (L.c (cr := cr) (β := β) M n (by omega)) (L.c (M + 2) 0 (by omega)) =
                  L.comp (L.c M 0 (by omega)) (L.c (M + 2) (n + 1) (by omega)) := by
        simpa using hc0
      rw [hc0']
    exact hsub
      (n + Ntail + L.twoMul (rWord (w2 (.c n 0 (by omega)) (.cdag n 1 (by omega)))))
      (n + (Ntail + L.twoMul (rWord (w2 (.c n 0 (by omega)) (.cdag n 1 (by omega))))))
      (n + (Ntail + L.twoMul (rWord (w2 (.c n 0 (by omega)) (.cdag n 1 (by omega))))) +
        L.twoMul (rWord (w2 (.c n 1 (by omega)) (.cdag n 0 (by omega)))))
      (n + Ntail + L.twoMul (rWord (Word.append (w2 (.c n 0 (by omega)) (.cdag n 1 (by omega))) (w2 (.c n 1 (by omega)) (.cdag n 0 (by omega))))))
      (by dsimp [w2, rWord, rGen, L.twoMul]; omega)
      (by dsimp [w2, rWord, rGen, L.twoMul])
      (by dsimp [w2, rWord, rGen, L.twoMul]; omega)
      (by dsimp [w2, rWord, rGen, L.twoMul, Word.append])
      _ _ _ _ _
  exact hlhs

private theorem rGen_c_pos {n j : Nat} (hj1 : 1 ≤ j) (hj : j < n + 2) :
    rGen (.c n j hj) = 0 := by
  cases j with | zero => omega | succ _ => rfl

private theorem rGen_cdag_pos {n j : Nat} (hj1 : 1 ≤ j) (hj : j < n + 2) :
    rGen (.cdag n j hj) = 0 := by
  cases j with | zero => omega | succ _ => rfl

private theorem rhoGen_c_pos {n j Ntail : Nat} (hj1 : 1 ≤ j) (hj : j < n + 2) :
    rhoGen (cr := cr) (β := β) (.c n j hj) Ntail =
    L.castRight (by rw [rGen_c_pos hj1 hj]; change n + Ntail + 2 = n + 2 + Ntail + 0; omega :
        n + Ntail + 2 = n + 2 + Ntail + L.twoMul (rGen (.c n j hj)))
      (L.c (n + Ntail) j (by omega)) := by
  cases j with | zero => omega | succ _ => rfl

private theorem rhoGen_cdag_pos {n j Ntail : Nat} (hj1 : 1 ≤ j) (hj : j < n + 2) :
    rhoGen (cr := cr) (β := β) (.cdag n j hj) Ntail =
    L.castLeft (by omega : n + Ntail + 2 = n + 2 + Ntail)
      (L.castRight (by rw [rGen_cdag_pos hj1 hj]; rfl :
          n + Ntail = n + Ntail + L.twoMul (rGen (.cdag n j hj)))
        (L.cdag (n + Ntail) j (by omega))) := by
  cases j with | zero => omega | succ _ => rfl

private theorem rhoWord_w2_cc (n j k Ntail : Nat)
    (hj1 : 1 ≤ j) (hj : j < n + 2) (hk1 : 1 ≤ k) (hk : k < n + 4) :
    rhoWord (cr := cr) (β := β) (w2 (.c n j hj) (.c (n + 2) k hk)) Ntail =
    L.castRight (by
        have h1 := rGen_c_pos hj1 hj; have h2 := rGen_c_pos hk1 hk
        have hr : rWord (w2 (.c n j hj) (.c (n + 2) k hk)) = 0 := by simp [w2, rWord, h1, h2]
        rw [hr]; change n + Ntail + 4 = n + 4 + Ntail + 0; omega :
        n + Ntail + 4 = n + 4 + Ntail + L.twoMul (rWord (w2 (.c n j hj) (.c (n + 2) k hk))))
      (L.comp (L.c (n + Ntail) j (by omega)) (L.c (n + Ntail + 2) k (by omega))) := by
  rw [rhoWord_w2, rhoGen_c_pos hj1 hj, rhoGen_c_pos hk1 hk]
  have hsub : ∀ (A1 A2 K1 K2 : Nat)
      (hA1 : A1 = n + Ntail + 2) (hA2 : A2 = n + Ntail + 2)
      (hK1 : K1 = n + Ntail + 4) (hK2 : K2 = n + Ntail + 4)
      (h1 : n + Ntail + 2 = A1) (h2 : A2 = A1) (h2' : A2 + 2 = K1) (h3 : K1 = K2) (h4 : n + Ntail + 4 = K2),
      L.castRight h3
        (L.comp (L.castRight h1 (L.c (cr := cr) (β := β) (n + Ntail) j (by omega)))
          (L.castLeft h2 (L.castRight h2' (L.c A2 k (by omega))))) =
      L.castRight h4 (L.comp (L.c (n + Ntail) j (by omega)) (L.c (n + Ntail + 2) k (by omega))) := by
    intro A1 A2 K1 K2 hA1 hA2 hK1 hK2 h1 h2 h2' h3 h4
    subst hA1; subst hA2; subst hK1; subst hK2
    simp only [L.castLeft_rfl, L.castRight_rfl]
  have h1 := rGen_c_pos hj1 hj; have h2 := rGen_c_pos hk1 hk
  have hr : rWord (w2 (.c n j hj) (.c (n + 2) k hk)) = 0 := by simp [w2, rWord, h1, h2]
  exact hsub (n + 2 + Ntail + L.twoMul (rGen (.c n j hj)))
    (n + 2 + (Ntail + L.twoMul (rGen (.c n j hj))))
    (n + 4 + (Ntail + L.twoMul (rGen (.c n j hj))) + L.twoMul (rGen (.c (n + 2) k hk)))
    (n + 4 + Ntail + L.twoMul (rWord (w2 (.c n j hj) (.c (n + 2) k hk))))
    (by rw [h1]; change n + 2 + Ntail + 0 = _; omega)
    (by rw [h1]; change n + 2 + (Ntail + 0) = _; omega)
    (by rw [h1, h2]; change n + 4 + (Ntail + 0) + 0 = _; omega)
    (by rw [hr]; change n + 4 + Ntail + 0 = _; omega)
    _ _ _ _ _

private theorem rhoWord_w2_dd (n j k Ntail : Nat)
    (hj1 : 1 ≤ j) (hj : j < n + 4) (hk1 : 1 ≤ k) (hk : k < n + 2) :
    rhoWord (cr := cr) (β := β) (w2 (.cdag (n + 2) j hj) (.cdag n k hk)) Ntail =
    L.castLeft (by omega : n + Ntail + 4 = n + 2 + 2 + Ntail)
      (L.castRight (by
          have h1 := rGen_cdag_pos hj1 hj; have h2 := rGen_cdag_pos hk1 hk
          have hr : rWord (w2 (.cdag (n + 2) j hj) (.cdag n k hk)) = 0 := by simp [w2, rWord, h1, h2]
          rw [hr]; rfl :
          n + Ntail = n + Ntail + L.twoMul (rWord (w2 (.cdag (n + 2) j hj) (.cdag n k hk))))
        (L.comp (L.cdag (n + Ntail + 2) j (by omega)) (L.cdag (n + Ntail) k (by omega)))) := by
  rw [rhoWord_w2, rhoGen_cdag_pos hj1 hj, rhoGen_cdag_pos hk1 hk]
  have hsub : ∀ (A0 A0' A1 B1 K1 K2 : Nat)
      (hA0 : A0 = n + Ntail + 2) (hA0' : A0' = n + Ntail + 2) (hA1 : A1 = n + Ntail + 2)
      (hB1 : B1 = n + Ntail) (hK1 : K1 = n + Ntail) (hK2 : K2 = n + Ntail)
      (h0 : A0 + 2 = n + 2 + 2 + Ntail) (h0r : A0 = A0') (h1 : A1 = A0') (h3 : B1 + 2 = A1)
      (h3r : B1 = K1) (h4 : K1 = K2) (h0' : n + Ntail + 4 = n + 2 + 2 + Ntail) (h5 : n + Ntail = K2),
      L.castRight h4
        (L.comp (L.castLeft h0 (L.castRight h0r (L.cdag (cr := cr) (β := β) A0 j (by omega))))
          (L.castLeft h1 (L.castLeft h3 (L.castRight h3r (L.cdag B1 k (by omega)))))) =
      L.castLeft h0' (L.castRight h5 (L.comp (L.cdag (n + Ntail + 2) j (by omega)) (L.cdag (n + Ntail) k (by omega)))) := by
    intro A0 A0' A1 B1 K1 K2 hA0 hA0' hA1 hB1 hK1 hK2 h0 h0r h1 h3 h3r h4 h0' h5
    subst hA0; subst hA0'; subst hA1; subst hB1; subst hK1; subst hK2
    simp only [L.castLeft_rfl, L.castRight_rfl, L.castLeft_comp]
  have h1 := rGen_cdag_pos hj1 hj; have h2 := rGen_cdag_pos hk1 hk
  have hr : rWord (w2 (.cdag (n + 2) j hj) (.cdag n k hk)) = 0 := by dsimp [w2, rWord]; rw [h1, h2]
  exact hsub (n + 2 + Ntail) (n + 2 + Ntail + L.twoMul (rGen (.cdag (n + 2) j hj)))
    (n + 2 + (Ntail + L.twoMul (rGen (.cdag (n + 2) j hj))))
    (n + (Ntail + L.twoMul (rGen (.cdag (n + 2) j hj))))
    (n + (Ntail + L.twoMul (rGen (.cdag (n + 2) j hj))) + L.twoMul (rGen (.cdag n k hk)))
    (n + Ntail + L.twoMul (rWord (w2 (.cdag (n + 2) j hj) (.cdag n k hk))))
    (by omega) (by rw [h1]; change n + 2 + Ntail + 0 = _; omega)
    (by rw [h1]; change n + 2 + (Ntail + 0) = _; omega)
    (by rw [h1]; change n + (Ntail + 0) = _; omega)
    (by rw [h1, h2]; change n + (Ntail + 0) + 0 = _; omega)
    (by rw [hr]; rfl) _ _ _ _ _ _ _ _

private theorem rhoWord_w2_dc (n j k Ntail : Nat)
    (hj1 : 1 ≤ j) (hj : j < n + 2) (hk1 : 1 ≤ k) (hk : k < n + 2) :
    rhoWord (cr := cr) (β := β) (w2 (.cdag n j hj) (.c n k hk)) Ntail =
    L.castLeft (by omega : n + Ntail + 2 = n + 2 + Ntail)
      (L.castRight (by
          have h1 := rGen_cdag_pos hj1 hj; have h2 := rGen_c_pos hk1 hk
          have hr : rWord (w2 (.cdag n j hj) (.c n k hk)) = 0 := by dsimp [w2, rWord]; rw [h1, h2]
          rw [hr]; change n + Ntail + 2 = n + 2 + Ntail + 0; omega :
          n + Ntail + 2 = n + 2 + Ntail + L.twoMul (rWord (w2 (.cdag n j hj) (.c n k hk))))
        (L.comp (L.cdag (n + Ntail) j (by omega)) (L.c (n + Ntail) k (by omega)))) := by
  rw [rhoWord_w2, rhoGen_cdag_pos hj1 hj, rhoGen_c_pos hk1 hk]
  have hsub : ∀ (A0 A0' A1 K1 K2 : Nat)
      (hA0 : A0 = n + Ntail) (hA0' : A0' = n + Ntail) (hA1 : A1 = n + Ntail)
      (hK1 : K1 = n + Ntail + 2) (hK2 : K2 = n + Ntail + 2)
      (h0 : A0 + 2 = n + 2 + Ntail) (h0r : A0 = A0') (h1 : A1 = A0') (h2 : A1 + 2 = K1) (h3 : K1 = K2)
      (h0' : n + Ntail + 2 = n + 2 + Ntail) (h4 : n + Ntail + 2 = K2),
      L.castRight h3
        (L.comp (L.castLeft h0 (L.castRight h0r (L.cdag (cr := cr) (β := β) A0 j (by omega))))
          (L.castLeft h1 (L.castRight h2 (L.c A1 k (by omega))))) =
      L.castLeft h0' (L.castRight h4 (L.comp (L.cdag (n + Ntail) j (by omega)) (L.c (n + Ntail) k (by omega)))) := by
    intro A0 A0' A1 K1 K2 hA0 hA0' hA1 hK1 hK2 h0 h0r h1 h2 h3 h0' h4
    subst hA0; subst hA0'; subst hA1; subst hK1; subst hK2
    simp only [L.castLeft_rfl, L.castRight_rfl, L.castLeft_comp]
  have h1 := rGen_cdag_pos hj1 hj; have h2 := rGen_c_pos hk1 hk
  have hr : rWord (w2 (.cdag n j hj) (.c n k hk)) = 0 := by dsimp [w2, rWord]; rw [h1, h2]
  exact hsub (n + Ntail) (n + Ntail + L.twoMul (rGen (.cdag n j hj)))
    (n + (Ntail + L.twoMul (rGen (.cdag n j hj))))
    (n + 2 + (Ntail + L.twoMul (rGen (.cdag n j hj))) + L.twoMul (rGen (.c n k hk)))
    (n + 2 + Ntail + L.twoMul (rWord (w2 (.cdag n j hj) (.c n k hk))))
    rfl (by rw [h1]; change n + Ntail + 0 = _; omega)
    (by rw [h1]; change n + (Ntail + 0) = _; omega)
    (by rw [h1, h2]; change n + 2 + (Ntail + 0) + 0 = _; omega)
    (by rw [hr]; change n + 2 + Ntail + 0 = _; omega)
    _ _ _ _ _ _ _

private theorem rhoWord_w2_cd (n j k Ntail : Nat)
    (hj1 : 1 ≤ j) (hj : j < n + 2) (hk1 : 1 ≤ k) (hk : k < n + 2) :
    rhoWord (cr := cr) (β := β) (w2 (.c n j hj) (.cdag n k hk)) Ntail =
    L.castRight (by
        have h1 := rGen_c_pos hj1 hj; have h2 := rGen_cdag_pos hk1 hk
        have hr : rWord (w2 (.c n j hj) (.cdag n k hk)) = 0 := by simp [w2, rWord, h1, h2]
        rw [hr]; rfl :
        n + Ntail = n + Ntail + L.twoMul (rWord (w2 (.c n j hj) (.cdag n k hk))))
      (L.comp (L.c (n + Ntail) j (by omega)) (L.cdag (n + Ntail) k (by omega))) := by
  rw [rhoWord_w2, rhoGen_c_pos hj1 hj, rhoGen_cdag_pos hk1 hk]
  have hsub : ∀ (A1 B1 B2 K1 K2 : Nat)
      (hA1 : A1 = n + Ntail + 2) (hB1 : B1 = n + Ntail)
      (hB2 : B2 = n + Ntail + 2) (hK1 : K1 = n + Ntail) (hK2 : K2 = n + Ntail)
      (h1 : n + Ntail + 2 = A1) (h2 : B2 = A1) (h3 : B1 + 2 = B2) (h3r : B1 = K1) (h4 : K1 = K2) (h5 : n + Ntail = K2),
      L.castRight h4
        (L.comp (L.castRight h1 (L.c (cr := cr) (β := β) (n + Ntail) j (by omega)))
          (L.castLeft h2 (L.castLeft h3 (L.castRight h3r (L.cdag B1 k (by omega)))))) =
      L.castRight h5 (L.comp (L.c (n + Ntail) j (by omega)) (L.cdag (n + Ntail) k (by omega))) := by
    intro A1 B1 B2 K1 K2 hA1 hB1 hB2 hK1 hK2 h1 h2 h3 h3r h4 h5
    subst hA1; subst hB1; subst hB2; subst hK1; subst hK2
    simp only [L.castLeft_rfl, L.castRight_rfl]
  have h1 := rGen_c_pos hj1 hj; have h2 := rGen_cdag_pos hk1 hk
  have hr : rWord (w2 (.c n j hj) (.cdag n k hk)) = 0 := by simp [w2, rWord, h1, h2]
  exact hsub (n + 2 + Ntail + L.twoMul (rGen (.c n j hj)))
    (n + (Ntail + L.twoMul (rGen (.c n j hj))))
    (n + 2 + (Ntail + L.twoMul (rGen (.c n j hj))))
    (n + (Ntail + L.twoMul (rGen (.c n j hj))) + L.twoMul (rGen (.cdag n k hk)))
    (n + Ntail + L.twoMul (rWord (w2 (.c n j hj) (.cdag n k hk))))
    (by rw [h1]; change n + 2 + Ntail + 0 = _; omega)
    (by rw [h1]; change n + (Ntail + 0) = _; omega)
    (by rw [h1]; change n + 2 + (Ntail + 0) = _; omega)
    (by rw [h1, h2]; change n + (Ntail + 0) + 0 = _; omega)
    (by rw [hr]; rfl) _ _ _ _ _ _

theorem rhoWord_25d_eq (n j : Nat) (hj1 : 1 ≤ j) (hj : j ≤ n + 1) (Ntail : Nat) :
    rhoWord (cr := cr) (β := β) (w2 (.c n j (by omega)) (.cdag n j (by omega))) Ntail =
    L.castRight (by
        have h1 := rGen_c_pos hj1 (by omega : j < n + 2)
        have h2 := rGen_cdag_pos hj1 (by omega : j < n + 2)
        have hr : rWord (w2 (.c n j (by omega)) (.cdag n j (by omega))) = 0 := by simp [w2, rWord, h1, h2]
        rw [hr]; rfl :
        n + Ntail = n + Ntail + L.twoMul (rWord (w2 (.c n j (by omega)) (.cdag n j (by omega)))))
      ((L.rmod (n + Ntail) (n + Ntail)).smul β (L.id (n + Ntail))) := by
  rw [rhoWord_w2_cd n j j Ntail hj1 (by omega) hj1 (by omega)]
  rw [L.c_cdag_eq (n + Ntail) j hj1 (by omega)]

private theorem rGen_c0 (n : Nat) (h : 0 < n + 2) :
    rGen (.c n 0 h) = 1 := rfl

private theorem rGen_cdag0 (n : Nat) (h : 0 < n + 2) :
    rGen (.cdag n 0 h) = 1 := rfl

private theorem rhoGen_c0 (n Ntail : Nat) (h : 0 < n + 2) :
    rhoGen (cr := cr) (β := β) (.c n 0 h) Ntail =
    L.castRight (by dsimp [rGen, L.twoMul]; omega : n + Ntail + 4 = n + 2 + Ntail + L.twoMul (rGen (.c n 0 h)))
      (L.comp (L.c (n + Ntail) 0 (by omega)) (L.c (n + Ntail + 2) (n + 2) (by omega))) := by
  dsimp only [rhoGen]
  exact L.comp_castRight _ _ _

private theorem rhoGen_cdag0 (n Ntail : Nat) (h : 0 < n + 2) :
    rhoGen (cr := cr) (β := β) (.cdag n 0 h) Ntail =
    L.castRight (by dsimp [rGen, L.twoMul]; omega : n + 2 + Ntail = n + Ntail + L.twoMul (rGen (.cdag n 0 h)))
      (L.omInv (n + 2 + Ntail)) := rfl

private theorem rhoWord_w2_c0_c (n j Ntail : Nat)
    (hj1 : 1 ≤ j) (hj : j < n + 4) :
    rhoWord (cr := cr) (β := β) (w2 (.c n 0 (by omega)) (.c (n + 2) j hj)) Ntail =
    L.castRight (by
        have h2 := rGen_c_pos hj1 hj
        have hr : rWord (w2 (.c n 0 (by omega)) (.c (n + 2) j hj)) = 1 := by dsimp [w2, rWord]; rw [h2]
        rw [hr]; change n + Ntail + 6 = n + 4 + Ntail + 2; omega :
        n + Ntail + 6 = n + 4 + Ntail + L.twoMul (rWord (w2 (.c n 0 (by omega)) (.c (n + 2) j hj))))
      (L.comp (L.comp (L.c (n + Ntail) 0 (by omega)) (L.c (n + Ntail + 2) (n + 2) (by omega)))
        (L.c (n + Ntail + 4) j (by omega))) := by
  rw [rhoWord_w2, rhoGen_c0, rhoGen_c_pos hj1 hj]
  have h1 := rGen_c0 n (by omega)
  have h2 := rGen_c_pos hj1 hj
  have hr : rWord (w2 (.c n 0 (by omega)) (.c (n + 2) j hj)) = 1 := by dsimp [w2, rWord]; rw [h2]
  have hsub : ∀ (A1 A2 A3 K1 : Nat)
      (hA1 : A1 = n + Ntail + 4) (hA2 : A2 = n + Ntail + 4) (hA3 : A3 = n + Ntail + 6) (hK1 : K1 = n + Ntail + 6)
      (h1 : n + Ntail + 4 = A1) (h2 : A2 = A1) (h3 : A2 + 2 = A3) (h4 : A3 = K1) (h5 : n + Ntail + 6 = K1),
      L.castRight h4 (L.comp (L.castRight h1 (L.comp (L.c (cr := cr) (β := β) (n + Ntail) 0 (by omega)) (L.c (n + Ntail + 2) (n + 2) (by omega))))
        (L.castLeft h2 (L.castRight h3 (L.c A2 j (by omega))))) =
      L.castRight h5 (L.comp (L.comp (L.c (n + Ntail) 0 (by omega)) (L.c (n + Ntail + 2) (n + 2) (by omega))) (L.c (n + Ntail + 4) j (by omega))) := by
    intro A1 A2 A3 K1 hA1 hA2 hA3 hK1 h1 h2 h3 h4 h5
    subst hA1; subst hA2; subst hA3; subst hK1; simp only [L.castLeft_rfl, L.castRight_rfl]
  exact hsub (n + 2 + Ntail + L.twoMul (rGen (.c n 0 (by omega))))
    (n + 2 + (Ntail + L.twoMul (rGen (.c n 0 (by omega)))))
    (n + 4 + (Ntail + L.twoMul (rGen (.c n 0 (by omega)))) + L.twoMul (rGen (.c (n + 2) j hj)))
    (n + 4 + Ntail + L.twoMul (rWord (w2 (.c n 0 (by omega)) (.c (n + 2) j hj))))
    (by rw [h1]; change n + 2 + Ntail + 2 = _; omega)
    (by rw [h1]; change n + 2 + (Ntail + 2) = _; omega)
    (by rw [h1, h2]; change n + 4 + (Ntail + 2) + 0 = _; omega)
    (by rw [hr]; change n + 4 + Ntail + 2 = _; omega) _ _ _ _ _

private theorem rhoWord_w2_c_c0 (n j Ntail : Nat)
    (hj1 : 1 ≤ j) (hj : j < n + 2) :
    rhoWord (cr := cr) (β := β) (w2 (.c n j hj) (.c (n + 2) 0 (by omega))) Ntail =
    L.castRight (by
        have h1 := rGen_c_pos hj1 hj
        have hr : rWord (w2 (.c n j hj) (.c (n + 2) 0 (by omega))) = 1 := by dsimp [w2, rWord]; rw [h1]; rfl
        rw [hr]; change n + Ntail + 6 = n + 4 + Ntail + 2; omega :
        n + Ntail + 6 = n + 4 + Ntail + L.twoMul (rWord (w2 (.c n j hj) (.c (n + 2) 0 (by omega)))))
      (L.comp (L.c (n + Ntail) j (by omega))
        (L.comp (L.c (n + Ntail + 2) 0 (by omega)) (L.c (n + Ntail + 4) (n + 4) (by omega)))) := by
  rw [rhoWord_w2, rhoGen_c_pos hj1 hj, rhoGen_c0]
  have h1 := rGen_c_pos hj1 hj
  have h2 := rGen_c0 (n + 2) (by omega)
  have hr : rWord (w2 (.c n j hj) (.c (n + 2) 0 (by omega))) = 1 := by dsimp [w2, rWord]; rw [h1]; rfl
  have hsub : ∀ (B1 B2 B0 B3 K2 : Nat)
      (hB1 : B1 = n + Ntail + 2) (hB2 : B2 = n + Ntail + 2) (hB0 : B0 = n + Ntail + 2)
      (hB3 : B3 = n + Ntail + 6) (hK2 : K2 = n + Ntail + 6)
      (h5 : n + Ntail + 2 = B1) (h6 : B0 = B1) (h7 : B0 + 4 = B3) (h8 : B3 = K2) (h9 : n + Ntail + 6 = K2),
      L.castRight h8 (L.comp (L.castRight h5 (L.c (cr := cr) (β := β) (n + Ntail) j (by omega)))
        (L.castLeft h6 (L.castRight h7 (L.comp (L.c B0 0 (by omega)) (L.c (B0 + 2) (n + 4) (by omega)))))) =
      L.castRight h9 (L.comp (L.c (n + Ntail) j (by omega))
        (L.comp (L.c (n + Ntail + 2) 0 (by omega)) (L.c (n + Ntail + 4) (n + 4) (by omega)))) := by
    intro B1 B2 B0 B3 K2 hB1 hB2 hB0 hB3 hK2 h5 h6 h7 h8 h9
    subst hB1; subst hB2; subst hB0; subst hB3; subst hK2; simp only [L.castLeft_rfl, L.castRight_rfl]
  exact hsub (n + 2 + Ntail + L.twoMul (rGen (.c n j hj)))
    (n + 2 + Ntail + L.twoMul (rGen (.c n j hj)))
    (n + 2 + (Ntail + L.twoMul (rGen (.c n j hj))))
    (n + 4 + (Ntail + L.twoMul (rGen (.c n j hj))) + L.twoMul (rGen (.c (n + 2) 0 (by omega))))
    (n + 4 + Ntail + L.twoMul (rWord (w2 (.c n j hj) (.c (n + 2) 0 (by omega)))))
    (by rw [h1]; change n + 2 + Ntail + 0 = _; omega)
    (by rw [h1]; change n + 2 + Ntail + 0 = _; omega)
    (by rw [h1]; change n + 2 + (Ntail + 0) = _; omega)
    (by rw [h1, h2]; change n + 4 + (Ntail + 0) + 2 = _; omega)
    (by rw [hr]; change n + 4 + Ntail + 2 = _; omega) _ _ _ _ _

private theorem rhoWord_w2_cdag0_cdag (n j Ntail : Nat)
    (hj1 : 1 ≤ j) (hj : j < n + 2) :
    rhoWord (cr := cr) (β := β) (w2 (.cdag (n + 2) 0 (by omega)) (.cdag n j hj)) Ntail =
    L.castLeft (by omega : n + Ntail + 4 = n + 4 + Ntail)
      (L.castRight (by
          have h2 := rGen_cdag_pos hj1 hj
          have hr : rWord (w2 (.cdag (n + 2) 0 (by omega)) (.cdag n j hj)) = 1 := by dsimp [w2, rWord]; rw [h2]
          rw [hr] :
          n + Ntail + 2 = n + Ntail + L.twoMul (rWord (w2 (.cdag (n + 2) 0 (by omega)) (.cdag n j hj))))
        (L.comp (L.omInv (n + Ntail + 4)) (L.cdag (n + Ntail + 2) j (by omega)))) := by
  rw [rhoWord_w2, rhoGen_cdag0, rhoGen_cdag_pos hj1 hj]
  have h1 := rGen_cdag0 (n + 2) (by omega)
  have h2 := rGen_cdag_pos hj1 hj
  have hr : rWord (w2 (.cdag (n + 2) 0 (by omega)) (.cdag n j hj)) = 1 := by dsimp [w2, rWord]; rw [h2]
  have hsub : ∀ (A1 M1 A2 A2' K1 : Nat)
      (hA1 : A1 = n + Ntail + 4) (hM1 : M1 = n + Ntail + 4)
      (hA2 : A2 = n + Ntail + 2) (hA2' : A2' = n + Ntail + 2) (hK1 : K1 = n + Ntail + 2)
      (h1 : A1 = M1) (h2a : A2 + 2 = A2 + 2) (h2b : A2 + 2 = M1) (h2' : A2 = A2') (h3 : A2' = K1)
      (hl : n + Ntail + 4 = A1) (hr0 : n + Ntail + 2 = K1),
      L.castRight h3 (L.comp (L.castRight h1 (L.omInv (cr := cr) (β := β) A1))
        (L.castLeft h2b (L.castLeft h2a (L.castRight h2' (L.cdag A2 j (by omega)))))) =
      L.castLeft hl (L.castRight hr0 (L.comp (L.omInv (n + Ntail + 4)) (L.cdag (n + Ntail + 2) j (by omega)))) := by
    intro A1 M1 A2 A2' K1 hA1 hM1 hA2 hA2' hK1 h1 h2a h2b h2' h3 hl hr0
    subst hA1; subst hM1; subst hA2; subst hA2'; subst hK1; simp only [L.castLeft_rfl, L.castRight_rfl]
  exact hsub (n + 2 + 2 + Ntail)
    (n + 2 + Ntail + L.twoMul (rGen (.cdag (n + 2) 0 (by omega))))
    (n + (Ntail + L.twoMul (rGen (.cdag (n + 2) 0 (by omega)))))
    (n + (Ntail + L.twoMul (rGen (.cdag (n + 2) 0 (by omega)))) + L.twoMul (rGen (.cdag n j hj)))
    (n + Ntail + L.twoMul (rWord (w2 (.cdag (n + 2) 0 (by omega)) (.cdag n j hj))))
    (by omega) (by rw [h1]; change n + 2 + Ntail + 2 = _; omega)
    (by rw [h1]; change n + (Ntail + 2) = _; omega)
    (by rw [h1, h2]; change n + (Ntail + 2) + 0 = _; omega)
    (by rw [hr]) _ rfl _ _ _ _ _

private theorem rhoWord_w2_cdag_cdag0 (n j Ntail : Nat)
    (hj1 : 1 ≤ j) (hj : j < n + 4) :
    rhoWord (cr := cr) (β := β) (w2 (.cdag (n + 2) j hj) (.cdag n 0 (by omega))) Ntail =
    L.castLeft (by omega : n + Ntail + 4 = n + 4 + Ntail)
      (L.castRight (by
          have h1 := rGen_cdag_pos hj1 hj
          have hr : rWord (w2 (.cdag (n + 2) j hj) (.cdag n 0 (by omega))) = 1 := by dsimp [w2, rWord]; rw [h1]; rfl
          rw [hr] :
          n + Ntail + 2 = n + Ntail + L.twoMul (rWord (w2 (.cdag (n + 2) j hj) (.cdag n 0 (by omega)))))
        (L.comp (L.cdag (n + Ntail + 2) j (by omega)) (L.omInv (n + Ntail + 2)))) := by
  rw [rhoWord_w2, rhoGen_cdag_pos hj1 hj, rhoGen_cdag0]
  have h1 := rGen_cdag_pos hj1 hj
  have h2 := rGen_cdag0 n (by omega)
  have hr : rWord (w2 (.cdag (n + 2) j hj) (.cdag n 0 (by omega))) = 1 := by dsimp [w2, rWord]; rw [h1]; rfl
  have hsub' : ∀ (B1 B2 B3 B3' K2 : Nat)
      (hB1 : B1 = n + Ntail + 2) (hB2 : B2 = n + Ntail + 2) (hB3 : B3 = n + Ntail + 2)
      (hB3' : B3' = n + Ntail + 2) (hK2 : K2 = n + Ntail + 2)
      (h4 : B1 + 2 = n + 4 + Ntail) (h4' : B1 = B2) (h5 : B3 = B2) (h5' : B3 = B3') (h6 : B3' = K2)
      (hl : n + Ntail + 4 = n + 4 + Ntail) (hr0 : n + Ntail + 2 = K2),
      L.castRight h6 (L.comp (L.castLeft h4 (L.castRight h4' (L.cdag (cr := cr) (β := β) B1 j (by omega))))
        (L.castLeft h5 (L.castRight h5' (L.omInv B3)))) =
      L.castLeft hl (L.castRight hr0 (L.comp (L.cdag (n + Ntail + 2) j (by omega)) (L.omInv (n + Ntail + 2)))) := by
    intro B1 B2 B3 B3' K2 hB1 hB2 hB3 hB3' hK2 h4 h4' h5 h5' h6 hl hr0
    subst hB1; subst hB2; subst hB3; subst hB3'; subst hK2; simp only [L.castLeft_rfl, L.castRight_rfl]
    rw [L.castLeft_comp]
  exact hsub' (n + 2 + Ntail) (n + 2 + Ntail + L.twoMul (rGen (.cdag (n + 2) j hj)))
    (n + 2 + (Ntail + L.twoMul (rGen (.cdag (n + 2) j hj))))
    (n + (Ntail + L.twoMul (rGen (.cdag (n + 2) j hj))) + L.twoMul (rGen (.cdag n 0 (by omega))))
    (n + Ntail + L.twoMul (rWord (w2 (.cdag (n + 2) j hj) (.cdag n 0 (by omega)))))
    (by omega) (by rw [h1]; change n + 2 + Ntail + 0 = _; omega)
    (by rw [h1]; change n + 2 + (Ntail + 0) = _; omega)
    (by rw [h1, h2]; change n + (Ntail + 0) + 2 = _; omega)
    (by rw [hr]) _ _ _ _ _ _ _

private theorem rhoWord_w2_cdag0_c (n j Ntail : Nat)
    (hj1 : 1 ≤ j) (hj : j < n + 2) :
    rhoWord (cr := cr) (β := β) (w2 (.cdag n 0 (by omega)) (.c n j hj)) Ntail =
    L.castRight (by
        have h2 := rGen_c_pos hj1 hj
        have hr : rWord (w2 (.cdag n 0 (by omega)) (.c n j hj)) = 1 := by dsimp [w2, rWord]; rw [h2]
        rw [hr] :
        n + 2 + Ntail + 2 = n + 2 + Ntail + L.twoMul (rWord (w2 (.cdag n 0 (by omega)) (.c n j hj))))
      (L.comp (L.omInv (n + 2 + Ntail)) (L.c (n + 2 + Ntail) j (by omega))) := by
  rw [rhoWord_w2, rhoGen_cdag0, rhoGen_c_pos hj1 hj]
  have h1 := rGen_cdag0 n (by omega)
  have h2 := rGen_c_pos hj1 hj
  have hr : rWord (w2 (.cdag n 0 (by omega)) (.c n j hj)) = 1 := by dsimp [w2, rWord]; rw [h2]
  have hsub : ∀ (A0 B0 K1 : Nat)
      (hA0 : A0 = n + 2 + Ntail) (hB0 : B0 = n + 2 + Ntail + 2) (hK1 : K1 = n + 2 + Ntail + 2)
      (h1 : n + 2 + Ntail = A0) (h1' : A0 = A0) (h2 : A0 + 2 = B0) (h2' : B0 = K1)
      (hr0 : n + 2 + Ntail + 2 = K1),
      L.castRight h2' (L.comp (L.castRight h1 (L.omInv (cr := cr) (β := β) (n + 2 + Ntail)))
        (L.castLeft h1' (L.castRight h2 (L.c A0 j (by omega))))) =
      L.castRight hr0 (L.comp (L.omInv (n + 2 + Ntail)) (L.c (n + 2 + Ntail) j (by omega))) := by
    intro A0 B0 K1 hA0 hB0 hK1 h1 h1' h2 h2' hr0
    subst hA0; subst hB0; subst hK1; simp only [L.castLeft_rfl, L.castRight_rfl]
  exact hsub (n + (Ntail + L.twoMul (rGen (.cdag n 0 (by omega)))))
    (n + 2 + (Ntail + L.twoMul (rGen (.cdag n 0 (by omega)))) + L.twoMul (rGen (.c n j hj)))
    (n + 2 + Ntail + L.twoMul (rWord (w2 (.cdag n 0 (by omega)) (.c n j hj))))
    (by rw [h1]; change n + (Ntail + 2) = _; omega)
    (by rw [h1, h2]; change n + 2 + (Ntail + 2) + 0 = _; omega)
    (by rw [hr]) _ _ _ _ _

private theorem rhoWord_w2_c_cdag0 (n j Ntail : Nat)
    (hj1 : 1 ≤ j) (hj : j < n + 2) :
    rhoWord (cr := cr) (β := β) (w2 (.c n j hj) (.cdag n 0 (by omega))) Ntail =
    L.castRight (by
        have h1 := rGen_c_pos hj1 hj
        have hr : rWord (w2 (.c n j hj) (.cdag n 0 (by omega))) = 1 := by dsimp [w2, rWord]; rw [h1]; rfl
        rw [hr] :
        n + Ntail + 2 = n + Ntail + L.twoMul (rWord (w2 (.c n j hj) (.cdag n 0 (by omega)))))
      (L.comp (L.c (n + Ntail) j (by omega)) (L.omInv (n + Ntail + 2))) := by
  rw [rhoWord_w2, rhoGen_c_pos hj1 hj, rhoGen_cdag0]
  have h1 := rGen_c_pos hj1 hj
  have h2 := rGen_cdag0 n (by omega)
  have hr : rWord (w2 (.c n j hj) (.cdag n 0 (by omega))) = 1 := by dsimp [w2, rWord]; rw [h1]; rfl
  have hsub : ∀ (B1 B3 B3' K2 : Nat)
      (hB1 : B1 = n + Ntail + 2) (hB3 : B3 = n + Ntail + 2) (hB3' : B3' = n + Ntail + 2) (hK2 : K2 = n + Ntail + 2)
      (h3 : n + Ntail + 2 = B1) (h4 : B3 = B1) (h4' : B3 = B3') (h5 : B3' = K2)
      (hr0 : n + Ntail + 2 = K2),
      L.castRight h5 (L.comp (L.castRight h3 (L.c (cr := cr) (β := β) (n + Ntail) j (by omega)))
        (L.castLeft h4 (L.castRight h4' (L.omInv B3)))) =
      L.castRight hr0 (L.comp (L.c (n + Ntail) j (by omega)) (L.omInv (n + Ntail + 2))) := by
    intro B1 B3 B3' K2 hB1 hB3 hB3' hK2 h3 h4 h4' h5 hr0
    subst hB1; subst hB3; subst hB3'; subst hK2; simp only [L.castLeft_rfl, L.castRight_rfl]
  exact hsub (n + 2 + Ntail + L.twoMul (rGen (.c n j hj)))
    (n + 2 + (Ntail + L.twoMul (rGen (.c n j hj))))
    (n + (Ntail + L.twoMul (rGen (.c n j hj))) + L.twoMul (rGen (.cdag n 0 (by omega))))
    (n + Ntail + L.twoMul (rWord (w2 (.c n j hj) (.cdag n 0 (by omega)))))
    (by rw [h1]; change n + 2 + Ntail + 0 = _; omega)
    (by rw [h1]; change n + 2 + (Ntail + 0) = _; omega)
    (by rw [h1, h2]; change n + (Ntail + 0) + 2 = _; omega)
    (by rw [hr]) _ _ _ _ _

private theorem rhoWord_w2_c0_cdag (n j Ntail : Nat)
    (hj1 : 1 ≤ j) (hj : j < n + 2) :
    rhoWord (cr := cr) (β := β) (w2 (.c n 0 (by omega)) (.cdag n j hj)) Ntail =
    L.castRight (by
        have h2 := rGen_cdag_pos hj1 hj
        have hr : rWord (w2 (.c n 0 (by omega)) (.cdag n j hj)) = 1 := by dsimp [w2, rWord]; rw [h2]
        rw [hr] :
        n + Ntail + 2 = n + Ntail + L.twoMul (rWord (w2 (.c n 0 (by omega)) (.cdag n j hj))))
      (L.comp (L.comp (L.c (n + Ntail) 0 (by omega)) (L.c (n + Ntail + 2) (n + 2) (by omega)))
        (L.cdag (n + Ntail + 2) j (by omega))) := by
  rw [rhoWord_w2, rhoGen_c0, rhoGen_cdag_pos hj1 hj]
  have h1 := rGen_c0 n (by omega)
  have h2 := rGen_cdag_pos hj1 hj
  have hr : rWord (w2 (.c n 0 (by omega)) (.cdag n j hj)) = 1 := by dsimp [w2, rWord]; rw [h2]
  have hsub : ∀ (A0 A1 A1' K1 : Nat)
      (hA0 : A0 = n + Ntail + 2) (hA1 : A1 = n + Ntail + 4) (hA1' : A1' = n + Ntail + 2) (hK1 : K1 = n + Ntail + 2)
      (h1 : n + Ntail + 4 = A1) (h2a : A0 + 2 = A0 + 2) (h2b : A0 + 2 = A1)
      (h2' : A0 = A1') (h3 : A1' = K1) (hr0 : n + Ntail + 2 = K1),
      L.castRight h3 (L.comp (L.castRight h1 (L.comp (L.c (cr := cr) (β := β) (n + Ntail) 0 (by omega)) (L.c (n + Ntail + 2) (n + 2) (by omega))))
        (L.castLeft h2b (L.castLeft h2a (L.castRight h2' (L.cdag A0 j (by omega)))))) =
      L.castRight hr0 (L.comp (L.comp (L.c (n + Ntail) 0 (by omega)) (L.c (n + Ntail + 2) (n + 2) (by omega)))
        (L.cdag (n + Ntail + 2) j (by omega))) := by
    intro A0 A1 A1' K1 hA0 hA1 hA1' hK1 h1 h2a h2b h2' h3 hr0
    subst hA0; subst hA1; subst hA1'; subst hK1; simp only [L.castLeft_rfl, L.castRight_rfl]
  exact hsub (n + (Ntail + L.twoMul (rGen (.c n 0 (by omega)))))
    (n + 2 + Ntail + L.twoMul (rGen (.c n 0 (by omega))))
    (n + (Ntail + L.twoMul (rGen (.c n 0 (by omega)))) + L.twoMul (rGen (.cdag n j hj)))
    (n + Ntail + L.twoMul (rWord (w2 (.c n 0 (by omega)) (.cdag n j hj))))
    (by rw [h1]; change n + (Ntail + 2) = _; omega)
    (by rw [h1]; change n + 2 + Ntail + 2 = _; omega)
    (by rw [h1, h2]; change n + (Ntail + 2) + 0 = _; omega)
    (by rw [hr]) _ rfl _ _ _ _

private theorem rhoWord_w2_cdag_c0 (n j Ntail : Nat)
    (hj1 : 1 ≤ j) (hj : j < n + 2) :
    rhoWord (cr := cr) (β := β) (w2 (.cdag n j hj) (.c n 0 (by omega))) Ntail =
    L.castLeft (by omega : n + Ntail + 2 = n + 2 + Ntail)
      (L.castRight (by
          have h1 := rGen_cdag_pos hj1 hj
          have hr : rWord (w2 (.cdag n j hj) (.c n 0 (by omega))) = 1 := by dsimp [w2, rWord]; rw [h1]; rfl
          rw [hr]; change n + Ntail + 4 = n + 2 + Ntail + 2; omega :
          n + Ntail + 4 = n + 2 + Ntail + L.twoMul (rWord (w2 (.cdag n j hj) (.c n 0 (by omega)))))
        (L.comp (L.cdag (n + Ntail) j (by omega))
          (L.comp (L.c (n + Ntail) 0 (by omega)) (L.c (n + Ntail + 2) (n + 2) (by omega))))) := by
  rw [rhoWord_w2, rhoGen_cdag_pos hj1 hj, rhoGen_c0]
  have h1 := rGen_cdag_pos hj1 hj
  have h2 := rGen_c0 n (by omega)
  have hr : rWord (w2 (.cdag n j hj) (.c n 0 (by omega))) = 1 := by dsimp [w2, rWord]; rw [h1]; rfl
  have hsub : ∀ (B0' B1 B2 K2 : Nat)
      (hB0' : B0' = n + Ntail) (hB1 : B1 = n + Ntail) (hB2 : B2 = n + Ntail + 4) (hK2 : K2 = n + Ntail + 4)
      (h4 : n + Ntail + 2 = n + 2 + Ntail) (h4' : n + Ntail = B0')
      (h5 : B1 = B0') (h5' : B1 + 4 = B2) (h6 : B2 = K2)
      (hl : n + Ntail + 2 = n + 2 + Ntail) (hr0 : n + Ntail + 4 = K2),
      L.castRight h6 (L.comp (L.castLeft h4 (L.castRight h4' (L.cdag (cr := cr) (β := β) (n + Ntail) j (by omega))))
        (L.castLeft h5 (L.castRight h5' (L.comp (L.c B1 0 (by omega)) (L.c (B1 + 2) (n + 2) (by omega)))))) =
      L.castLeft hl (L.castRight hr0 (L.comp (L.cdag (n + Ntail) j (by omega))
        (L.comp (L.c (n + Ntail) 0 (by omega)) (L.c (n + Ntail + 2) (n + 2) (by omega))))) := by
    intro B0' B1 B2 K2 hB0' hB1 hB2 hK2 h4 h4' h5 h5' h6 hl hr0
    subst hB0'; subst hB1; subst hB2; subst hK2; simp only [L.castLeft_rfl, L.castRight_rfl]
    rw [L.castLeft_comp]
  exact hsub (n + Ntail + L.twoMul (rGen (.cdag n j hj)))
    (n + (Ntail + L.twoMul (rGen (.cdag n j hj))))
    (n + 2 + (Ntail + L.twoMul (rGen (.cdag n j hj))) + L.twoMul (rGen (.c n 0 (by omega))))
    (n + 2 + Ntail + L.twoMul (rWord (w2 (.cdag n j hj) (.c n 0 (by omega)))))
    (by rw [h1]; change n + Ntail + 0 = _; omega)
    (by rw [h1]; change n + (Ntail + 0) = _; omega)
    (by rw [h1, h2]; change n + 2 + (Ntail + 0) + 2 = _; omega)
    (by rw [hr]; change n + 2 + Ntail + 2 = _; omega)
    _ _ _ _ _ _ _

theorem rhoWord_BaseLRel_of :
    ∀ {A B : Nat} {w₁ w₂ : Word A B},
    BaseLRel cr β (.of w₁) (.of w₂) →
    ∀ (hr : rWord w₁ = rWord w₂) (Ntail : Nat),
    rhoWord (cr := cr) (β := β) w₁ Ntail =
    L.castRight (by rw [hr] :
        B + Ntail + L.twoMul (rWord w₂) = B + Ntail + L.twoMul (rWord w₁))
      (rhoWord w₂ Ntail) := by
  intro A B w₁ w₂ hrel hr Ntail
  cases hrel with
  | rel_25a_le _ j k hj1 hjk hk =>
    let n := A
    rw [rhoWord_w2_cc n j k Ntail hj1 (by omega) (by omega) (by omega)]
    rw [rhoWord_w2_cc n (k - 2) j Ntail (by omega) (by omega) hj1 (by omega)]
    rw [L.castRight_castRight]; congr 1
    exact L.c_c_le (n + Ntail) j k hj1 hjk (by omega)
  | rel_25a_ge _ j k hk1 hkj hj =>
    let n := A
    rw [rhoWord_w2_cc n j k Ntail (by omega) (by omega) hk1 (by omega)]
    rw [rhoWord_w2_cc n k (j + 2) Ntail hk1 (by omega) (by omega) (by omega)]
    rw [L.castRight_castRight]; congr 1
    exact L.c_c_ge (n + Ntail) j k hk1 hkj (by omega)
  | rel_25b_le _ j k hj1 hjk hk =>
    let n := B
    rw [rhoWord_w2_dd n j k Ntail hj1 (by omega) (by omega) (by omega)]
    rw [rhoWord_w2_dd n (k + 2) j Ntail (by omega) (by omega) hj1 (by omega)]
    have hsub : ∀ (K1 K2 : Nat) (hK1 : K1 = n + Ntail) (hK2 : K2 = n + Ntail)
        (h1 : n + Ntail = K1) (h2 : n + Ntail = K2) (h3 : K2 = K1),
        L.castLeft (by omega : n + Ntail + 4 = n + 2 + 2 + Ntail)
          (L.castRight h1 (L.comp (L.cdag (cr := cr) (β := β) (n + Ntail + 2) j (by omega)) (L.cdag (n + Ntail) k (by omega)))) =
        L.castRight h3 (L.castLeft (by omega : n + Ntail + 4 = n + 2 + 2 + Ntail)
          (L.castRight h2 (L.comp (L.cdag (n + Ntail + 2) (k + 2) (by omega)) (L.cdag (n + Ntail) j (by omega))))) := by
      intro K1 K2 hK1 hK2 h1 h2 h3; subst hK1; subst hK2
      rw [L.castRight_castLeft, L.castRight_rfl, L.castRight_rfl, L.castRight_rfl]
      congr 1; exact L.cdag_cdag_le (n + Ntail) j k hj1 hjk (by omega)
    exact hsub
      (n + Ntail + L.twoMul (rWord (w2 (.cdag (n + 2) j (by omega)) (.cdag n k (by omega)))))
      (n + Ntail + L.twoMul (rWord (w2 (.cdag (n + 2) (k + 2) (by omega)) (.cdag n j (by omega)))))
      (by have h1 := rGen_cdag_pos hj1 (by omega : j < n + 4); have h2 := rGen_cdag_pos (by omega : 1 ≤ k) (by omega : k < n + 2); dsimp [w2, rWord]; rw [h1, h2]; rfl)
      (by have h1 := rGen_cdag_pos (by omega : 1 ≤ k + 2) (by omega : k + 2 < n + 4); have h2 := rGen_cdag_pos hj1 (by omega : j < n + 2); dsimp [w2, rWord]; rw [h1, h2]; rfl)
      _ _ _
  | rel_25b_ge _ j k hk1 hkj hj =>
    let n := B
    rw [rhoWord_w2_dd n j k Ntail (by omega) (by omega) hk1 (by omega)]
    rw [rhoWord_w2_dd n k (j - 2) Ntail hk1 (by omega) (by omega) (by omega)]
    have hsub : ∀ (K1 K2 : Nat) (hK1 : K1 = n + Ntail) (hK2 : K2 = n + Ntail)
        (h1 : n + Ntail = K1) (h2 : n + Ntail = K2) (h3 : K2 = K1),
        L.castLeft (by omega : n + Ntail + 4 = n + 2 + 2 + Ntail)
          (L.castRight h1 (L.comp (L.cdag (cr := cr) (β := β) (n + Ntail + 2) j (by omega)) (L.cdag (n + Ntail) k (by omega)))) =
        L.castRight h3 (L.castLeft (by omega : n + Ntail + 4 = n + 2 + 2 + Ntail)
          (L.castRight h2 (L.comp (L.cdag (n + Ntail + 2) k (by omega)) (L.cdag (n + Ntail) (j - 2) (by omega))))) := by
      intro K1 K2 hK1 hK2 h1 h2 h3; subst hK1; subst hK2
      rw [L.castRight_castLeft, L.castRight_rfl, L.castRight_rfl, L.castRight_rfl]
      congr 1; exact L.cdag_cdag_ge (n + Ntail) j k hk1 hkj (by omega)
    exact hsub
      (n + Ntail + L.twoMul (rWord (w2 (.cdag (n + 2) j (by omega)) (.cdag n k (by omega)))))
      (n + Ntail + L.twoMul (rWord (w2 (.cdag (n + 2) k (by omega)) (.cdag n (j - 2) (by omega)))))
      (by have h1 := rGen_cdag_pos (by omega : 1 ≤ j) (by omega : j < n + 4); have h2 := rGen_cdag_pos hk1 (by omega : k < n + 2); dsimp [w2, rWord]; rw [h1, h2]; rfl)
      (by have h1 := rGen_cdag_pos hk1 (by omega : k < n + 4); have h2 := rGen_cdag_pos (by omega : 1 ≤ j - 2) (by omega : j - 2 < n + 2); dsimp [w2, rWord]; rw [h1, h2]; rfl)
      _ _ _
  | rel_25c_lt n j k hj1 hjk hk =>
    rw [rhoWord_w2_dc n j k Ntail hj1 (by omega) (by omega) (by omega)]
    rw [rhoWord_w2_cd (n + 2) (k + 2) j Ntail (by omega) (by omega) hj1 (by omega)]
    have hsub : ∀ (M K : Nat) (hM : M = n + Ntail + 2) (hK : K = n + Ntail + 2)
        (h1 : n + Ntail + 2 = M) (h2 : n + Ntail + 2 = K) (h3 : M = K),
        L.castLeft h1 (L.castRight h2 (L.comp (L.cdag (cr := cr) (β := β) (n + Ntail) j (by omega)) (L.c (n + Ntail) k (by omega)))) =
        L.castRight h3 (L.comp (L.c M (k + 2) (by omega)) (L.cdag M j (by omega))) := by
      intro M K hM hK h1 h2 h3; subst hM; subst hK; simp only [L.castLeft_rfl, L.castRight_rfl]
      exact L.cdag_c_lt (n + Ntail) j k hj1 hjk (by omega)
    rw [L.castRight_castRight]
    exact hsub (n + 2 + Ntail)
      (n + 2 + Ntail + L.twoMul (rWord (w2 (.cdag n j (by omega)) (.c n k (by omega)))))
      (by omega)
      (by have h1 := rGen_cdag_pos hj1 (by omega : j < n + 2); have h2 := rGen_c_pos (by omega : 1 ≤ k) (by omega : k < n + 2); dsimp [w2, rWord]; rw [h1, h2]; change n + 2 + Ntail + 0 = _; omega)
      _ _ _
  | rel_25c_eq1 n j hj1 hj =>
    rw [rhoWord_w2_dc n j j Ntail hj1 (by omega) hj1 (by omega)]
    rw [rhoWord_w2_cd (n + 2) j (j + 2) Ntail hj1 (by omega) (by omega) (by omega)]
    have hsub : ∀ (M K : Nat) (hM : M = n + Ntail + 2) (hK : K = n + Ntail + 2)
        (h1 : n + Ntail + 2 = M) (h2 : n + Ntail + 2 = K) (h3 : M = K),
        L.castLeft h1 (L.castRight h2 (L.comp (L.cdag (cr := cr) (β := β) (n + Ntail) j (by omega)) (L.c (n + Ntail) j (by omega)))) =
        L.castRight h3 (L.comp (L.c M j (by omega)) (L.cdag M (j + 2) (by omega))) := by
      intro M K hM hK h1 h2 h3; subst hM; subst hK; simp only [L.castLeft_rfl, L.castRight_rfl]
      exact L.cdag_c_eq1 (n + Ntail) j hj1 (by omega)
    rw [L.castRight_castRight]
    exact hsub (n + 2 + Ntail)
      (n + 2 + Ntail + L.twoMul (rWord (w2 (.cdag n j (by omega)) (.c n j (by omega)))))
      (by omega)
      (by have h1 := rGen_cdag_pos hj1 (by omega : j < n + 2); have h2 := rGen_c_pos hj1 (by omega : j < n + 2); dsimp [w2, rWord]; rw [h1, h2]; change n + 2 + Ntail + 0 = _; omega)
      _ _ _
  | rel_25c_eq2 n j hj1 hj =>
    rw [rhoWord_w2_dc n j j Ntail hj1 (by omega) hj1 (by omega)]
    rw [rhoWord_w2_cd (n + 2) (j + 2) j Ntail (by omega) (by omega) hj1 (by omega)]
    have hsub : ∀ (M K : Nat) (hM : M = n + Ntail + 2) (hK : K = n + Ntail + 2)
        (h1 : n + Ntail + 2 = M) (h2 : n + Ntail + 2 = K) (h3 : M = K),
        L.castLeft h1 (L.castRight h2 (L.comp (L.cdag (cr := cr) (β := β) (n + Ntail) j (by omega)) (L.c (n + Ntail) j (by omega)))) =
        L.castRight h3 (L.comp (L.c M (j + 2) (by omega)) (L.cdag M j (by omega))) := by
      intro M K hM hK h1 h2 h3; subst hM; subst hK; simp only [L.castLeft_rfl, L.castRight_rfl]
      exact L.cdag_c_eq2 (n + Ntail) j hj1 (by omega)
    rw [L.castRight_castRight]
    exact hsub (n + 2 + Ntail)
      (n + 2 + Ntail + L.twoMul (rWord (w2 (.cdag n j (by omega)) (.c n j (by omega)))))
      (by omega)
      (by have h1 := rGen_cdag_pos hj1 (by omega : j < n + 2); have h2 := rGen_c_pos hj1 (by omega : j < n + 2); dsimp [w2, rWord]; rw [h1, h2]; change n + 2 + Ntail + 0 = _; omega)
      _ _ _
  | rel_25c_gt n j k hk1 hkj hj =>
    rw [rhoWord_w2_dc n j k Ntail (by omega) (by omega) hk1 (by omega)]
    rw [rhoWord_w2_cd (n + 2) k (j + 2) Ntail hk1 (by omega) (by omega) (by omega)]
    have hsub : ∀ (M K : Nat) (hM : M = n + Ntail + 2) (hK : K = n + Ntail + 2)
        (h1 : n + Ntail + 2 = M) (h2 : n + Ntail + 2 = K) (h3 : M = K),
        L.castLeft h1 (L.castRight h2 (L.comp (L.cdag (cr := cr) (β := β) (n + Ntail) j (by omega)) (L.c (n + Ntail) k (by omega)))) =
        L.castRight h3 (L.comp (L.c M k (by omega)) (L.cdag M (j + 2) (by omega))) := by
      intro M K hM hK h1 h2 h3; subst hM; subst hK; simp only [L.castLeft_rfl, L.castRight_rfl]
      exact L.cdag_c_gt (n + Ntail) j k hk1 hkj (by omega)
    rw [L.castRight_castRight]
    exact hsub (n + 2 + Ntail)
      (n + 2 + Ntail + L.twoMul (rWord (w2 (.cdag n j (by omega)) (.c n k (by omega)))))
      (by omega)
      (by have h1 := rGen_cdag_pos (by omega : 1 ≤ j) (by omega : j < n + 2); have h2 := rGen_c_pos hk1 (by omega : k < n + 2); dsimp [w2, rWord]; rw [h1, h2]; change n + 2 + Ntail + 0 = _; omega)
      _ _ _
  | rel_25d_le n j k hj1 hjk hk =>
    rw [rhoWord_w2_cd (n + 2) j k Ntail hj1 (by omega) (by omega) (by omega)]
    rw [rhoWord_w2_dc n (k - 2) j Ntail (by omega) (by omega) hj1 (by omega)]
    have hsub : ∀ (M K : Nat) (hM : M = n + Ntail + 2) (hK : K = n + Ntail + 2)
        (h1 : M = K) (h2 : n + Ntail + 2 = M) (h3 : n + Ntail + 2 = K),
        L.castRight h1 (L.comp (L.c (cr := cr) (β := β) M j (by omega)) (L.cdag M k (by omega))) =
        L.castLeft h2 (L.castRight h3
          (L.comp (L.cdag (n + Ntail) (k - 2) (by omega)) (L.c (n + Ntail) j (by omega)))) := by
      intro M K hM hK h1 h2 h3; subst hM; subst hK; simp only [L.castLeft_rfl, L.castRight_rfl]
      exact L.c_cdag_le (n + Ntail) j k hj1 hjk (by omega)
    rw [L.castRight_castLeft, L.castRight_castRight]
    exact hsub (n + 2 + Ntail)
      (n + 2 + Ntail + L.twoMul (rWord (w2 (.c (n + 2) j (by omega)) (.cdag (n + 2) k (by omega)))))
      (by omega)
      (by have h1 := rGen_c_pos hj1 (by omega : j < n + 4); have h2 := rGen_cdag_pos (by omega : 1 ≤ k) (by omega : k < n + 4); dsimp [w2, rWord]; rw [h1, h2]; change n + 2 + Ntail + 0 = _; omega)
      _ _ _
  | rel_25d_adj1 _ j hj1 hj =>
    let n := A
    rw [rhoWord_w2_cd n j (j + 1) Ntail hj1 (by omega) (by omega) (by omega)]
    dsimp only [rhoWord]
    congr 1
    exact L.c_cdag_adj1 (n + Ntail) j hj1 (by omega)
  | rel_25d_adj2 _ j hj1 hj =>
    let n := A
    rw [rhoWord_w2_cd n (j + 1) j Ntail (by omega) (by omega) hj1 (by omega)]
    dsimp only [rhoWord]
    congr 1
    exact L.c_cdag_adj2 (n + Ntail) j hj1 (by omega)
  | rel_25d_ge n j k hk1 hkj hj =>
    rw [rhoWord_w2_cd (n + 2) j k Ntail (by omega) (by omega) hk1 (by omega)]
    rw [rhoWord_w2_dc n k (j - 2) Ntail hk1 (by omega) (by omega) (by omega)]
    have hsub : ∀ (M K : Nat) (hM : M = n + Ntail + 2) (hK : K = n + Ntail + 2)
        (h1 : M = K) (h2 : n + Ntail + 2 = M) (h3 : n + Ntail + 2 = K),
        L.castRight h1 (L.comp (L.c (cr := cr) (β := β) M j (by omega)) (L.cdag M k (by omega))) =
        L.castLeft h2 (L.castRight h3
          (L.comp (L.cdag (n + Ntail) k (by omega)) (L.c (n + Ntail) (j - 2) (by omega)))) := by
      intro M K hM hK h1 h2 h3; subst hM; subst hK; simp only [L.castLeft_rfl, L.castRight_rfl]
      exact L.c_cdag_ge (n + Ntail) j k hk1 hkj (by omega)
    rw [L.castRight_castLeft, L.castRight_castRight]
    exact hsub (n + 2 + Ntail)
      (n + 2 + Ntail + L.twoMul (rWord (w2 (.c (n + 2) j (by omega)) (.cdag (n + 2) k (by omega)))))
      (by omega)
      (by have h1 := rGen_c_pos (by omega : 1 ≤ j) (by omega : j < n + 4); have h2 := rGen_cdag_pos hk1 (by omega : k < n + 4); dsimp [w2, rWord]; rw [h1, h2]; change n + 2 + Ntail + 0 = _; omega)
      _ _ _
  | rel_25e _ j hj2 hj =>
    let n := A
    rw [rhoWord_w2_c0_c n j Ntail (by omega) (by omega)]
    rw [rhoWord_w2_c_c0 n (j - 1) Ntail (by omega) (by omega)]
    rw [L.castRight_castRight]; congr 1
    let M := n + Ntail
    rw [L.comp_assoc (L.c M 0 _)]
    have hge := L.c_c_ge (cr := cr) (β := β) (M + 2) (n + 2) j (by omega) (by omega) (by omega)
    rw [hge, ← L.comp_assoc (L.c M 0 _)]
    have hc0 := L.c0_c (cr := cr) (β := β) M j (by omega) (by omega)
    rw [hc0, L.comp_assoc]
  | rel_25f _ j hj1 hj =>
    let n := B
    rw [rhoWord_w2_cdag0_cdag n j Ntail hj1 (by omega)]
    rw [rhoWord_w2_cdag_cdag0 n (j + 1) Ntail (by omega) (by omega)]
    rw [L.castRight_castLeft, L.castRight_castRight]; congr 2
    exact L.omInv_cdag_j (n + Ntail + 1) j hj1 (by omega)
  | rel_25g n j hj1 hj =>
    rw [rhoWord_w2_cdag0_c n j Ntail hj1 (by omega)]
    rw [rhoWord_w2_c_cdag0 (n + 2) (j + 1) Ntail (by omega) (by omega)]
    rw [L.castRight_castRight]; congr 1
    have hsub : ∀ (M1 M2 : Nat) (hM : M1 = M2) (hM2 : M2 = n + Ntail + 1 + 1),
        L.comp (L.omInv (cr := cr) (β := β) M1) (L.c M1 j (by omega)) =
        L.comp (L.c M1 (j + 1) (by omega)) (L.omInv (M1 + 2)) := by
      intro M1 M2 hM hM2; subst hM; subst hM2
      exact (L.c_j1_omInv (n + Ntail + 1) j hj1 (by omega)).symm
    exact hsub (n + 2 + Ntail) (n + Ntail + 1 + 1) (by omega) rfl
  | rel_25h_1 _ =>
    rw [rhoWord_w2_c0_cdag A 1 Ntail (by omega) (by omega)]
    rw [rhoWord_w2_c_cdag0 A (A + 1) Ntail (by omega) (by omega)]
    rw [L.castRight_castRight]; congr 1
    let M := A + Ntail
    cases A with
    | zero =>
      change L.comp (L.comp (L.c M 0 _) (L.c (M + 2) 2 _)) (L.cdag (M + 2) 1 _) =
             L.comp (L.c M 1 _) (L.omInv (M + 2))
      rw [L.comp_assoc, L.c_cdag_adj2 (M + 2) 1 (by omega) (by omega), L.comp_id, L.c1_omInv M]
    | succ n' =>
      change L.comp (L.comp (L.c M 0 _) (L.c (M + 2) (n' + 3) _)) (L.cdag (M + 2) 1 _) =
             L.comp (L.c M (n' + 2) _) (L.omInv (M + 2))
      rw [L.comp_assoc]
      have hge := L.c_cdag_ge (cr := cr) (β := β) M (n' + 3) 1 (by omega) (by omega) (by omega)
      have hge' : L.comp (L.c (cr := cr) (β := β) (M + 2) (n' + 3) (by omega)) (L.cdag (M + 2) 1 (by omega)) =
                  L.comp (L.cdag M 1 (by omega)) (L.c M (n' + 1) (by omega)) := by
        simpa using hge
      rw [hge', ← L.comp_assoc, L.c0_cdag1 M, ← L.omInv_eq_c_last_cdag0 M]
      unfold L.omInv
      rw [← L.comp_assoc (L.c M (n' + 2) _)]
      have hc0 := (L.c0_c (cr := cr) (β := β) M (n' + 3) (by omega) (by omega)).symm
      have hc0' : L.comp (L.c (cr := cr) (β := β) M (n' + 2) (by omega)) (L.c (M + 2) 0 (by omega)) =
                  L.comp (L.c M 0 (by omega)) (L.c (M + 2) (n' + 3) (by omega)) := by
        simpa using hc0
      rw [hc0', L.comp_assoc (L.c M 0 _) (L.c (M + 2) (n' + 3) _), hge', ← L.comp_assoc, L.c0_cdag1 M, ← L.omInv_eq_c_last_cdag0 M]
  | rel_25h_mid n j hj2 hj =>
    rw [rhoWord_w2_c0_cdag (n + 2) j Ntail (by omega) (by omega)]
    rw [rhoWord_w2_cdag_c0 n (j - 1) Ntail (by omega) (by omega)]
    have hsub : ∀ (M2 K1 K2 : Nat)
        (hM2 : M2 = n + Ntail + 2) (hK1 : K1 = n + Ntail + 4) (hK2 : K2 = n + Ntail + 4)
        (h1 : M2 + 2 = K1) (h2 : n + Ntail + 2 = M2) (h3 : n + Ntail + 4 = K2) (h4 : K2 = K1),
        L.castRight h1
          (L.comp (L.comp (L.c (cr := cr) (β := β) M2 0 (by omega)) (L.c (M2 + 2) (n + 2 + 2) (by omega)))
            (L.cdag (M2 + 2) j (by omega))) =
        L.castRight h4 (L.castLeft h2 (L.castRight h3
          (L.comp (L.cdag (n + Ntail) (j - 1) (by omega))
            (L.comp (L.c (n + Ntail) 0 (by omega)) (L.c (n + Ntail + 2) (n + 2) (by omega)))))) := by
      intro M2 K1 K2 hM2 hK1 hK2 h1 h2 h3 h4
      subst hM2; subst hK1; subst hK2; simp only [L.castLeft_rfl, L.castRight_rfl]
      let M := n + Ntail
      rw [L.comp_assoc]
      have hge := L.c_cdag_ge (cr := cr) (β := β) (M + 2) (n + 4) j (by omega) (by omega) (by omega)
      have hge' : L.comp (L.c (cr := cr) (β := β) (M + 4) (n + 4) (by omega)) (L.cdag (M + 4) j (by omega)) =
                  L.comp (L.cdag (M + 2) j (by omega)) (L.c (M + 2) (n + 2) (by omega)) := by
        simpa using hge
      rw [hge', ← L.comp_assoc]
      have hmid := L.c0_cdag_mid (cr := cr) (β := β) M j hj2 (by omega)
      rw [hmid, L.comp_assoc]
    have h1 := rGen_c0 (n + 2) (by omega)
    have h2 := rGen_cdag_pos (by omega : 1 ≤ j) (by omega : j < n + 4)
    have h3 := rGen_cdag_pos (by omega : 1 ≤ j - 1) (by omega : j - 1 < n + 2)
    have h4 := rGen_c0 n (by omega)
    exact hsub (n + 2 + Ntail)
      (n + 2 + Ntail + L.twoMul (rWord (w2 (.c (n + 2) 0 (by omega)) (.cdag (n + 2) j (by omega)))))
      (n + 2 + Ntail + L.twoMul (rWord (w2 (.cdag n (j - 1) (by omega)) (.c n 0 (by omega)))))
      (by omega)
      (by dsimp [w2, rWord]; rw [h1, h2]; change n + 2 + Ntail + 2 = _; omega)
      (by dsimp [w2, rWord]; rw [h3, h4]; change n + 2 + Ntail + 2 = _; omega)
      _ _ _ _
  | rel_25h_last _ =>
    rw [rhoWord_w2_c0_cdag A (A + 1) Ntail (by omega) (by omega)]
    rw [rhoWord_w2_c_cdag0 A 1 Ntail (by omega) (by omega)]
    rw [L.castRight_castRight]; congr 1
    let M := A + Ntail
    rw [L.comp_assoc, L.c_cdag_adj2 (M + 2) (A + 1) (by omega) (by omega), L.comp_id, L.c1_omInv M]
  | rel_25i_1 n hn =>
    exfalso; simp [w4, rWord, rGen] at hr
  | rel_25i_2 n hn =>
    exfalso; simp [w4, rWord, rGen] at hr

end RhoProps

/-! ## 6. General m-Fold Fusion & Equivalence with Iterated Binary Fusion -/

section MFoldFusion
variable {R : Type} {cr : CRing R} {β : R}

theorem sumAcc_map_add2 (b : Nat) (Ns : List Nat) :
    L.sumAcc b (Ns.map (· + 2)) = L.sumAcc b Ns + L.twoMul Ns.length := by
  induction Ns generalizing b with
  | nil => rfl
  | cons N rest ih =>
    dsimp only [List.map, L.sumAcc, List.length, L.twoMul]
    rw [show b + (N + 2) = (b + N) + 2 by omega, L.sumAcc_add, ih (b + N)]
    have := L.twoMul_eq rest.length
    omega

def mFoldParity : List (Family cr β) → Bool
  | [] => false
  | F :: fs => xor F.parity (mFoldParity fs)

theorem mFoldParity_one (F : Family cr β) : mFoldParity [F] = F.parity := by
  simp [mFoldParity]

theorem mFoldParity_snoc (fs : List (Family cr β)) (B : Family cr β) :
    mFoldParity (fs ++ [B]) = xor (mFoldParity fs) B.parity := by
  induction fs with
  | nil => simp [mFoldParity]
  | cons F fs ih =>
    dsimp only [List.cons_append, mFoldParity]
    rw [ih, Bool.xor_assoc]

@[reducible] def mFoldAdm : List (Family cr β) → List Nat → Prop
  | [], [] => True
  | F :: fs, N :: Ns => F.adm N ∧ mFoldAdm fs Ns
  | _, _ => False

theorem mFoldAdm_map_add2 {fs : List (Family cr β)} {Ns : List Nat} (h : mFoldAdm fs Ns) :
    mFoldAdm fs (Ns.map (· + 2)) := by
  induction fs generalizing Ns with
  | nil =>
    cases Ns with
    | nil => trivial
    | cons _ _ => exact False.elim h
  | cons F fs ih =>
    cases Ns with
    | nil => exact False.elim h
    | cons N Ns => exact ⟨F.adm_add2 h.1, ih h.2⟩

theorem mFoldAdm_snoc {fs : List (Family cr β)} {Ns : List Nat} {B : Family cr β} {Nb : Nat}
    (hfs : mFoldAdm fs Ns) (hB : B.adm Nb) : mFoldAdm (fs ++ [B]) (Ns ++ [Nb]) := by
  induction fs generalizing Ns with
  | nil =>
    cases Ns with
    | nil => exact ⟨hB, trivial⟩
    | cons _ _ => exact False.elim hfs
  | cons F fs ih =>
    cases Ns with
    | nil => exact False.elim hfs
    | cons N Ns => exact ⟨hfs.1, ih hfs.2⟩

theorem mFoldAdm_snoc_inv {fs : List (Family cr β)} {B : Family cr β} {Ns' : List Nat}
    (h : mFoldAdm (fs ++ [B]) Ns') : ∃ Ns Nb, Ns' = Ns ++ [Nb] ∧ mFoldAdm fs Ns ∧ B.adm Nb := by
  induction fs generalizing Ns' with
  | nil =>
    cases Ns' with
    | nil => exact False.elim h
    | cons Nb rest =>
      cases rest with
      | nil => exact ⟨[], Nb, rfl, trivial, h.1⟩
      | cons _ _ => exact False.elim h.2
  | cons F fs ih =>
    cases Ns' with
    | nil => exact False.elim h
    | cons N rest =>
      obtain ⟨Ns, Nb, hEq, hAdm, hNb⟩ := ih h.2
      exact ⟨N :: Ns, Nb, by rw [hEq]; rfl, ⟨h.1, hAdm⟩, hNb⟩

private theorem parity_add_mod2 (b N : Nat) :
    ((b + N) % 2 == 1) = xor (b % 2 == 1) (N % 2 == 1) := by
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have hN : N % 2 = 0 ∨ N % 2 = 1 := by omega
  rcases hb with h | h <;> rcases hN with k | k <;>
    simp [Nat.add_mod, h, k]

theorem mFoldAdm_parity_acc (b : Nat) {fs : List (Family cr β)} {Ns : List Nat}
    (h : mFoldAdm fs Ns) : (L.sumAcc b Ns % 2 == 1) = xor (b % 2 == 1) (mFoldParity fs) := by
  induction fs generalizing b Ns with
  | nil =>
    cases Ns with
    | nil => simp [L.sumAcc, mFoldParity]
    | cons _ _ => exact False.elim h
  | cons F fs ih =>
    cases Ns with
    | nil => exact False.elim h
    | cons N Ns =>
      dsimp only [L.sumAcc, mFoldParity]
      rw [ih (b + N) h.2, parity_add_mod2, h.1, Bool.xor_assoc]

theorem mFoldAdm_parity {fs : List (Family cr β)} {Ns : List Nat} (h : mFoldAdm fs Ns) :
    (L.sumAcc 0 Ns % 2 == 1) = mFoldParity fs := by
  have := mFoldAdm_parity_acc 0 h
  simpa using this

@[reducible] def MFamVec : List (Family cr β) → List Nat → Type
  | [], [] => PUnit
  | F :: fs, N :: Ns => F.Obj N × MFamVec fs Ns
  | _, _ => PEmpty

def MFamVec.nil : MFamVec (cr := cr) (β := β) [] [] := PUnit.unit

def MFamVec.cons {F : Family cr β} {fs : List (Family cr β)} {N : Nat} {Ns : List Nat}
    (u : F.Obj N) (rest : MFamVec fs Ns) : MFamVec (F :: fs) (N :: Ns) := (u, rest)

def MFamVec.snoc : {fs : List (Family cr β)} → {Ns : List Nat} →
    MFamVec fs Ns → {B : Family cr β} → {Nb : Nat} → B.Obj Nb → MFamVec (fs ++ [B]) (Ns ++ [Nb])
  | [], [], _, _, _, v => (v, PUnit.unit)
  | _ :: _, _ :: _, (u, rest), _, _, v => (u, MFamVec.snoc rest v)
  | [], _ :: _, e, _, _, _ => PEmpty.elim e
  | _ :: _, [], e, _, _, _ => PEmpty.elim e

def MFamVec.mapCdags0 : {fs : List (Family cr β)} → {Ns : List Nat} →
    MFamVec fs Ns → MFamVec fs (Ns.map (· + 2))
  | [], [], _ => PUnit.unit
  | F :: _, N :: _, (u, rest) => (F.act (L.cdag N 0 (by omega)) u, MFamVec.mapCdags0 rest)
  | [], _ :: _, e => PEmpty.elim e
  | _ :: _, [], e => PEmpty.elim e

def MFamVec.cast {fs : List (Family cr β)} {Ns₁ Ns₂ : List Nat} (h : Ns₁ = Ns₂)
    (v : MFamVec fs Ns₁) : MFamVec fs Ns₂ := h ▸ v

theorem MFamVec.cast_cons {F : Family cr β} {fs : List (Family cr β)} {N : Nat} {Ns₁ Ns₂ : List Nat}
    (h : Ns₁ = Ns₂) (u : F.Obj N) (rest : MFamVec fs Ns₁) :
    MFamVec.cast (congrArg (N :: ·) h) (MFamVec.cons u rest) = MFamVec.cons u (MFamVec.cast h rest) := by
  subst h; rfl

theorem MFamVec.mapCdags0_snoc {fs : List (Family cr β)} {Ns : List Nat} {B : Family cr β} {Nb : Nat}
    (vec : MFamVec fs Ns) (v : B.Obj Nb) :
    (vec.snoc v).mapCdags0 =
    MFamVec.cast (@List.map_append _ _ (· + 2) Ns [Nb]).symm
      (vec.mapCdags0.snoc (B.act (L.cdag Nb 0 (by omega)) v)) := by
  induction fs generalizing Ns with
  | nil =>
    cases Ns with
    | nil => rfl
    | cons _ _ => exact PEmpty.elim vec
  | cons F fs ih =>
    cases Ns with
    | nil => exact PEmpty.elim vec
    | cons N Ns =>
      cases vec with
      | mk u rest =>
        show MFamVec.cons (F.act (L.cdag N 0 (by omega)) u) (rest.snoc v).mapCdags0 =
             MFamVec.cast _ (MFamVec.cons (F.act (L.cdag N 0 (by omega)) u) (rest.mapCdags0.snoc (B.act (L.cdag Nb 0 (by omega)) v)))
        rw [ih rest]
        exact (MFamVec.cast_cons _ _ _).symm

inductive MVecAdd : {fs : List (Family cr β)} → {Ns : List Nat} →
    MFamVec fs Ns → MFamVec fs Ns → MFamVec fs Ns → Prop where
  | here {F : Family cr β} {fs : List (Family cr β)} {N : Nat} {Ns : List Nat}
      (u₁ u₂ : F.Obj N) (rest : MFamVec fs Ns) :
      MVecAdd (fs := F :: fs) (Ns := N :: Ns) (u₁, rest) (u₂, rest) ((F.rmod N).add u₁ u₂, rest)
  | there {F : Family cr β} {fs : List (Family cr β)} {N : Nat} {Ns : List Nat}
      (u : F.Obj N) {r₁ r₂ r₃ : MFamVec fs Ns} :
      MVecAdd r₁ r₂ r₃ → MVecAdd (fs := F :: fs) (Ns := N :: Ns) (u, r₁) (u, r₂) (u, r₃)

inductive MVecSmul (r : R) : {fs : List (Family cr β)} → {Ns : List Nat} →
    MFamVec fs Ns → MFamVec fs Ns → Prop where
  | here {F : Family cr β} {fs : List (Family cr β)} {N : Nat} {Ns : List Nat}
      (u : F.Obj N) (rest : MFamVec fs Ns) :
      MVecSmul r (fs := F :: fs) (Ns := N :: Ns) (u, rest) ((F.rmod N).smul r u, rest)
  | there {F : Family cr β} {fs : List (Family cr β)} {N : Nat} {Ns : List Nat}
      (u : F.Obj N) {r₁ r₂ : MFamVec fs Ns} :
      MVecSmul r r₁ r₂ → MVecSmul r (fs := F :: fs) (Ns := N :: Ns) (u, r₁) (u, r₂)

inductive MVecC : (off j : Nat) → {fs : List (Family cr β)} → {Ns₁ Ns₂ : List Nat} →
    MFamVec fs Ns₁ → MFamVec fs Ns₂ → Prop where
  | here {off j : Nat} {F : Family cr β} {fs : List (Family cr β)} {n : Nat} {Ns : List Nat}
      (hj1 : off + 1 ≤ j) (hj : j ≤ off + n + 1)
      (u : F.Obj (n + 2)) (rest : MFamVec fs Ns) :
      MVecC off j (fs := F :: fs) (Ns₁ := (n + 2) :: Ns) (Ns₂ := n :: Ns)
        (u, rest) (F.act (L.c n (j - off) (by omega)) u, rest)
  | there {off j : Nat} {F : Family cr β} {fs : List (Family cr β)} {N : Nat} {Ns₁ Ns₂ : List Nat}
      (u : F.Obj N) {r₁ : MFamVec fs Ns₁} {r₂ : MFamVec fs Ns₂} :
      MVecC (off + N) j r₁ r₂ → MVecC off j (fs := F :: fs) (Ns₁ := N :: Ns₁) (Ns₂ := N :: Ns₂) (u, r₁) (u, r₂)

theorem MVecC.adm {off j : Nat} {fs : List (Family cr β)} {Ns₁ Ns₂ : List Nat}
    {r₁ : MFamVec fs Ns₁} {r₂ : MFamVec fs Ns₂} (hc : MVecC off j r₁ r₂) :
    mFoldAdm fs Ns₁ → mFoldAdm fs Ns₂ := by
  induction hc with
  | @here off j F fs n Ns hj1 hj u rest =>
    intro h; exact ⟨F.adm_ofGen h.1 (.cdag n 0 (by omega)), h.2⟩
  | there u hc ih =>
    intro h; exact ⟨h.1, ih h.2⟩

theorem MVecC.sum {off j : Nat} {fs : List (Family cr β)} {Ns₁ Ns₂ : List Nat}
    {r₁ : MFamVec fs Ns₁} {r₂ : MFamVec fs Ns₂} (hc : MVecC off j r₁ r₂) :
    L.sumAcc off Ns₁ = L.sumAcc off Ns₂ + 2 := by
  induction hc with
  | @here off j F fs n Ns hj1 hj u rest =>
    dsimp only [L.sumAcc]
    rw [show off + (n + 2) = (off + n) + 2 by omega, L.sumAcc_add]
  | there u hc ih => exact ih

theorem MVecC.bound {off j : Nat} {fs : List (Family cr β)} {Ns₁ Ns₂ : List Nat}
    {r₁ : MFamVec fs Ns₁} {r₂ : MFamVec fs Ns₂} (hc : MVecC off j r₁ r₂) :
    off + 1 ≤ j ∧ j ≤ L.sumAcc off Ns₂ + 1 := by
  induction hc with
  | @here off j F fs n Ns hj1 hj u rest =>
    have := L.le_sumAcc (off + n) Ns
    exact ⟨hj1, by dsimp only [L.sumAcc]; omega⟩
  | @there off j F fs N Ns₁ Ns₂ u r₁ r₂ hc ih =>
    exact ⟨by omega, ih.2⟩

inductive MVecCdag : (off j : Nat) → {fs : List (Family cr β)} → {Ns₁ Ns₂ : List Nat} →
    MFamVec fs Ns₁ → MFamVec fs Ns₂ → Prop where
  | here {off j : Nat} {F : Family cr β} {fs : List (Family cr β)} {N : Nat} {Ns : List Nat}
      (hj1 : off + 1 ≤ j) (hj : j ≤ off + N + 1)
      (u : F.Obj N) (rest : MFamVec fs Ns) :
      MVecCdag off j (fs := F :: fs) (Ns₁ := N :: Ns) (Ns₂ := (N + 2) :: Ns)
        (u, rest) (F.act (L.cdag N (j - off) (by omega)) u, rest)
  | there {off j : Nat} {F : Family cr β} {fs : List (Family cr β)} {N : Nat} {Ns₁ Ns₂ : List Nat}
      (u : F.Obj N) {r₁ : MFamVec fs Ns₁} {r₂ : MFamVec fs Ns₂} :
      MVecCdag (off + N) j r₁ r₂ → MVecCdag off j (fs := F :: fs) (Ns₁ := N :: Ns₁) (Ns₂ := N :: Ns₂) (u, r₁) (u, r₂)

theorem MVecCdag.adm {off j : Nat} {fs : List (Family cr β)} {Ns₁ Ns₂ : List Nat}
    {r₁ : MFamVec fs Ns₁} {r₂ : MFamVec fs Ns₂} (hc : MVecCdag off j r₁ r₂) :
    mFoldAdm fs Ns₁ → mFoldAdm fs Ns₂ := by
  induction hc with
  | @here off j F fs N Ns hj1 hj u rest =>
    intro h; exact ⟨F.adm_add2 h.1, h.2⟩
  | there u hc ih =>
    intro h; exact ⟨h.1, ih h.2⟩

theorem MVecCdag.sum {off j : Nat} {fs : List (Family cr β)} {Ns₁ Ns₂ : List Nat}
    {r₁ : MFamVec fs Ns₁} {r₂ : MFamVec fs Ns₂} (hc : MVecCdag off j r₁ r₂) :
    L.sumAcc off Ns₂ = L.sumAcc off Ns₁ + 2 := by
  induction hc with
  | @here off j F fs N Ns hj1 hj u rest =>
    dsimp only [L.sumAcc]
    rw [show off + (N + 2) = (off + N) + 2 by omega, L.sumAcc_add]
  | there u hc ih => exact ih

theorem MVecCdag.bound {off j : Nat} {fs : List (Family cr β)} {Ns₁ Ns₂ : List Nat}
    {r₁ : MFamVec fs Ns₁} {r₂ : MFamVec fs Ns₂} (hc : MVecCdag off j r₁ r₂) :
    off + 1 ≤ j ∧ j ≤ L.sumAcc off Ns₁ + 1 := by
  induction hc with
  | @here off j F fs N Ns hj1 hj u rest =>
    have := L.le_sumAcc (off + N) Ns
    exact ⟨hj1, by dsimp only [L.sumAcc]; omega⟩
  | @there off j F fs N Ns₁ Ns₂ u r₁ r₂ hc ih =>
    exact ⟨by omega, ih.2⟩

structure MGen (fs : List (Family cr β)) (N : Nat) : Type where
  Ns : List Nat
  hNs : mFoldAdm fs Ns
  diag : L cr β N (L.sumAcc 0 Ns)
  vec : MFamVec fs Ns

inductive MRel : (fs : List (Family cr β)) → (N : Nat) →
    ModExpr R (MGen fs N) → ModExpr R (MGen fs N) → Prop where
  | lin_diag_add {fs : List (Family cr β)} {N : Nat} {Ns : List Nat} (hNs : mFoldAdm fs Ns)
      (d1 d2 : L cr β N (L.sumAcc 0 Ns)) (vec : MFamVec fs Ns) :
      MRel fs N
        (.of ⟨Ns, hNs, (L.rmod N (L.sumAcc 0 Ns)).add d1 d2, vec⟩)
        (.add (.of ⟨Ns, hNs, d1, vec⟩) (.of ⟨Ns, hNs, d2, vec⟩))
  | lin_diag_smul {fs : List (Family cr β)} {N : Nat} {Ns : List Nat} (hNs : mFoldAdm fs Ns)
      (r : R) (d1 : L cr β N (L.sumAcc 0 Ns)) (vec : MFamVec fs Ns) :
      MRel fs N
        (.of ⟨Ns, hNs, (L.rmod N (L.sumAcc 0 Ns)).smul r d1, vec⟩)
        (.smul r (.of ⟨Ns, hNs, d1, vec⟩))
  | lin_vec_add {fs : List (Family cr β)} {N : Nat} {Ns : List Nat} (hNs : mFoldAdm fs Ns)
      (d1 : L cr β N (L.sumAcc 0 Ns)) {v₁ v₂ v₃ : MFamVec fs Ns}
      (hadd : MVecAdd v₁ v₂ v₃) :
      MRel fs N
        (.of ⟨Ns, hNs, d1, v₃⟩)
        (.add (.of ⟨Ns, hNs, d1, v₁⟩) (.of ⟨Ns, hNs, d1, v₂⟩))
  | lin_vec_smul {fs : List (Family cr β)} {N : Nat} {Ns : List Nat} (hNs : mFoldAdm fs Ns)
      (r : R) (d1 : L cr β N (L.sumAcc 0 Ns)) {v₁ v₂ : MFamVec fs Ns}
      (hsmul : MVecSmul r v₁ v₂) :
      MRel fs N
        (.of ⟨Ns, hNs, d1, v₂⟩)
        (.smul r (.of ⟨Ns, hNs, d1, v₁⟩))
  -- (5.2a): c_j . vec = vec' (1 <= j <= sum - 1 in slot i)
  | rel_a {fs : List (Family cr β)} {N : Nat} {Ns₁ Ns₂ : List Nat} (hNs₁ : mFoldAdm fs Ns₁)
      {v₁ : MFamVec fs Ns₁} {v₂ : MFamVec fs Ns₂} (j : Nat) (hc : MVecC 0 j v₁ v₂)
      (d1 : L cr β N (L.sumAcc 0 Ns₂)) :
      MRel fs N
        (.of ⟨Ns₁, hNs₁, L.comp d1 (L.castRight hc.sum.symm (L.c (L.sumAcc 0 Ns₂) j (by have := hc.bound; omega))), v₁⟩)
        (.of ⟨Ns₂, hc.adm hNs₁, d1, v₂⟩)
  -- (5.2b): cdag_j . vec = vec' (1 <= j <= sum + 1 in slot i)
  | rel_b {fs : List (Family cr β)} {N : Nat} {Ns₁ Ns₂ : List Nat} (hNs₁ : mFoldAdm fs Ns₁)
      {v₁ : MFamVec fs Ns₁} {v₂ : MFamVec fs Ns₂} (j : Nat) (hc : MVecCdag 0 j v₁ v₂)
      (d1 : L cr β N (L.sumAcc 0 Ns₂)) :
      MRel fs N
        (.of ⟨Ns₁, hNs₁, L.comp d1 (L.castLeft hc.sum.symm (L.cdag (L.sumAcc 0 Ns₁) j (by have := hc.bound; omega))), v₁⟩)
        (.of ⟨Ns₂, hc.adm hNs₁, d1, v₂⟩)
  -- (5.2c): Omega . (u₁ ⊗ u₂ ⊗ ... ⊗ u_m) = c_{N₁} ... . (Omega u₁ ⊗ cdag_0 u₂ ⊗ ... ⊗ cdag_0 u_m), N₁ > 0
  | rel_c {F : Family cr β} {rest : List (Family cr β)} {N na : Nat} {rNs : List Nat}
      (hNs : mFoldAdm (F :: rest) ((na + 1) :: rNs))
      (hNs' : mFoldAdm (F :: rest) ((na + 1) :: rNs.map (· + 2)))
      (d1 : L cr β N (L.sumAcc 0 ((na + 1) :: rNs)))
      (u₁ : F.Obj (na + 1)) (rVec : MFamVec rest rNs) :
      MRel (F :: rest) N
        (.of ⟨(na + 1) :: rNs, hNs, L.comp d1 (L.om (L.sumAcc 0 ((na + 1) :: rNs))), (u₁, rVec)⟩)
        (.of ⟨(na + 1) :: rNs.map (· + 2), hNs',
          L.comp d1 (L.castLeft (by simp [L.sumAcc] : L.sumAcc (na + 1) rNs = L.sumAcc 0 ((na + 1) :: rNs))
            (L.castRight (by
                rw [show L.sumAcc 0 ((na + 1) :: rNs.map (· + 2)) = L.sumAcc (na + 1) (rNs.map (· + 2)) by simp [L.sumAcc]]
                rw [sumAcc_map_add2] :
                L.sumAcc (na + 1) rNs + L.twoMul rNs.length =
                L.sumAcc 0 ((na + 1) :: rNs.map (· + 2)))
              (L.cChainAt (na + 1) (na + 1) rNs (L.cChainOk_le (na + 1) (na + 1) (by omega) rNs)))),
          (F.act (L.om (na + 1)) u₁, rVec.mapCdags0)⟩)

abbrev MObj (fs : List (Family cr β)) (N : Nat) : Type :=
  QuotMod cr (MGen fs N) (MRel fs N)

def mFoldOf (fs : List (Family cr β)) {N : Nat} (g : MGen fs N) : MObj fs N := QuotMod.of g

private def mFoldActGen (fs : List (Family cr β)) {N' N : Nat} (dp : L cr β N' N)
    (g : MGen fs N) : MObj fs N' :=
  mFoldOf fs ⟨g.Ns, g.hNs, L.comp dp g.diag, g.vec⟩

private def mFoldActMap (fs : List (Family cr β)) {N' N : Nat} (dp : L cr β N' N) :
    RLinMap (QuotMod.rmod (cr := cr) (α := MGen fs N) (rel := MRel fs N))
            (QuotMod.rmod (cr := cr) (α := MGen fs N') (rel := MRel fs N')) :=
  QuotMod.lift QuotMod.rmod (mFoldActGen fs dp) (by
    intro x y hrel
    cases hrel with
    | lin_diag_add hNs d1 d2 vec =>
      change mFoldOf fs ⟨_, hNs, L.comp dp ((L.rmod N _).add d1 d2), vec⟩ = _
      rw [L.comp_add_right]
      exact QuotMod.sound (MRel.lin_diag_add hNs _ _ vec)
    | lin_diag_smul hNs r d1 vec =>
      change mFoldOf fs ⟨_, hNs, L.comp dp ((L.rmod N _).smul r d1), vec⟩ = _
      rw [L.comp_smul_right]
      exact QuotMod.sound (MRel.lin_diag_smul hNs r _ vec)
    | lin_vec_add hNs d1 hadd =>
      exact QuotMod.sound (MRel.lin_vec_add hNs (L.comp dp d1) hadd)
    | lin_vec_smul hNs r d1 hsmul =>
      exact QuotMod.sound (MRel.lin_vec_smul hNs r (L.comp dp d1) hsmul)
    | rel_a hNs₁ j hc d1 =>
      dsimp only [QuotMod.evalExpr, mFoldActGen]
      rw [← L.comp_assoc]
      exact QuotMod.sound (MRel.rel_a hNs₁ j hc (L.comp dp d1))
    | rel_b hNs₁ j hc d1 =>
      dsimp only [QuotMod.evalExpr, mFoldActGen]
      rw [← L.comp_assoc]
      exact QuotMod.sound (MRel.rel_b hNs₁ j hc (L.comp dp d1))
    | rel_c hNs hNs' d1 u₁ rVec =>
      dsimp only [QuotMod.evalExpr, mFoldActGen]
      rw [← L.comp_assoc, ← L.comp_assoc]
      exact QuotMod.sound (MRel.rel_c hNs hNs' (L.comp dp d1) u₁ rVec))

def mFoldFusion (fs : List (Family cr β)) : Family cr β where
  parity := mFoldParity fs
  Obj := MObj fs
  rmod _ := QuotMod.rmod
  act dp x := (mFoldActMap fs dp).toFun x
  act_add_left {N' N} d1 d2 := QuotMod.ext_of QuotMod.rmod (φ := {
      toFun := fun x => (mFoldActMap fs ((L.rmod N' N).add d1 d2)).toFun x
      map_add := (mFoldActMap fs _).map_add
      map_smul := (mFoldActMap fs _).map_smul
    }) (ψ := {
      toFun := fun x => QuotMod.rmod.add ((mFoldActMap fs d1).toFun x) ((mFoldActMap fs d2).toFun x)
      map_add := fun x y => by
        rw [(mFoldActMap fs d1).map_add, (mFoldActMap fs d2).map_add]
        rw [QuotMod.rmod.add_assoc, ← QuotMod.rmod.add_assoc ((mFoldActMap fs d1).toFun y),
            QuotMod.rmod.add_comm ((mFoldActMap fs d1).toFun y), QuotMod.rmod.add_assoc, ← QuotMod.rmod.add_assoc]
      map_smul := fun r x => by rw [(mFoldActMap fs d1).map_smul, (mFoldActMap fs d2).map_smul, QuotMod.rmod.smul_add]
    }) (fun g => by
      change mFoldOf fs ⟨g.Ns, g.hNs, L.comp ((L.rmod N' N).add d1 d2) g.diag, g.vec⟩ = _
      rw [L.comp_add_left]
      exact QuotMod.sound (MRel.lin_diag_add g.hNs _ _ g.vec))
  act_smul_left {N' N} r d1 := QuotMod.ext_of QuotMod.rmod (φ := {
      toFun := fun x => (mFoldActMap fs ((L.rmod N' N).smul r d1)).toFun x
      map_add := (mFoldActMap fs _).map_add
      map_smul := (mFoldActMap fs _).map_smul
    }) (ψ := {
      toFun := fun x => QuotMod.rmod.smul r ((mFoldActMap fs d1).toFun x)
      map_add := fun x y => by rw [(mFoldActMap fs d1).map_add, QuotMod.rmod.smul_add]
      map_smul := fun s x => by rw [(mFoldActMap fs d1).map_smul, ← QuotMod.rmod.mul_smul, cr.mul_comm, QuotMod.rmod.mul_smul]
    }) (fun g => by
      change mFoldOf fs ⟨g.Ns, g.hNs, L.comp ((L.rmod N' N).smul r d1) g.diag, g.vec⟩ = _
      rw [L.comp_smul_left]
      exact QuotMod.sound (MRel.lin_diag_smul g.hNs r _ g.vec))
  act_add_right dp := (mFoldActMap fs dp).map_add
  act_smul_right r dp := (mFoldActMap fs dp).map_smul r
  act_id {N} := QuotMod.ext_of QuotMod.rmod (φ := mFoldActMap fs (L.id N))
    (ψ := { toFun := fun x => x, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl })
    (fun g => by
      change mFoldOf fs ⟨g.Ns, g.hNs, L.comp (L.id N) g.diag, g.vec⟩ = mFoldOf fs g
      rw [L.id_comp])
  act_comp {N'' N' N} d2 d1 := QuotMod.ext_of QuotMod.rmod
    (φ := mFoldActMap fs (L.comp d2 d1))
    (ψ := {
      toFun := fun x => (mFoldActMap fs d2).toFun ((mFoldActMap fs d1).toFun x)
      map_add := fun x y => by rw [(mFoldActMap fs d1).map_add, (mFoldActMap fs d2).map_add]
      map_smul := fun r x => by rw [(mFoldActMap fs d1).map_smul, (mFoldActMap fs d2).map_smul] })
    (fun g => by
      change mFoldOf fs ⟨g.Ns, g.hNs, L.comp (L.comp d2 d1) g.diag, g.vec⟩ =
             mFoldOf fs ⟨g.Ns, g.hNs, L.comp d2 (L.comp d1 g.diag), g.vec⟩
      rw [L.comp_assoc])

-- Part (i): m-fold fusion presentation is well-defined as a family of EPTL modules
theorem mFoldFusion_well_defined (fs : List (Family cr β)) :
    ∃ M : Family cr β, M = mFoldFusion (cr := cr) (β := β) fs :=
  ⟨mFoldFusion fs, rfl⟩

-- Helper relations in mFoldFusion for snoc-structured vectors
theorem MVecC.snoc_last {fs : List (Family cr β)} {Ns : List Nat} {B : Family cr β} {nb j off : Nat}
    (hj1 : 1 ≤ j) (hj : j ≤ nb + 1) (vec : MFamVec fs Ns) (v : B.Obj (nb + 2)) :
    MVecC off (j + L.sumAcc off Ns) (vec.snoc v) (vec.snoc (B.act (L.c nb j (by omega)) v)) := by
  induction fs generalizing Ns off with
  | nil =>
    cases Ns with
    | nil =>
      have hc := MVecC.here (off := off) (j := j + off) (fs := []) (Ns := [])
        (by omega) (by omega) v MFamVec.nil
      have hidx : (j + off) - off = j := by omega
      have hact : ∀ (k : Nat) (hk : k = j) (hkp : k < nb + 2),
          B.act (L.c nb k hkp) v = B.act (L.c nb j (by omega)) v := by
        intro k hk _; subst hk; rfl
      rw [hact ((j + off) - off) hidx] at hc
      exact hc
    | cons _ _ => exact PEmpty.elim vec
  | cons F fs ih =>
    cases Ns with
    | nil => exact PEmpty.elim vec
    | cons N Ns => exact MVecC.there vec.1 (ih vec.2 (off := off + N))

theorem MVecCdag.snoc_last {fs : List (Family cr β)} {Ns : List Nat} {B : Family cr β} {Nb j off : Nat}
    (hj1 : 1 ≤ j) (hj : j ≤ Nb + 1) (vec : MFamVec fs Ns) (v : B.Obj Nb) :
    MVecCdag off (j + L.sumAcc off Ns) (vec.snoc v) (vec.snoc (B.act (L.cdag Nb j (by omega)) v)) := by
  induction fs generalizing Ns off with
  | nil =>
    cases Ns with
    | nil =>
      have hc := MVecCdag.here (off := off) (j := j + off) (fs := []) (Ns := [])
        (by omega) (by omega) v MFamVec.nil
      have hidx : (j + off) - off = j := by omega
      have hact : ∀ (k : Nat) (hk : k = j) (hkp : k < Nb + 2),
          B.act (L.cdag Nb k hkp) v = B.act (L.cdag Nb j (by omega)) v := by
        intro k hk _; subst hk; rfl
      rw [hact ((j + off) - off) hidx] at hc
      exact hc
    | cons _ _ => exact PEmpty.elim vec
  | cons F fs ih =>
    cases Ns with
    | nil => exact PEmpty.elim vec
    | cons N Ns => exact MVecCdag.there vec.1 (ih vec.2 (off := off + N))

theorem MVecC.of_left {fs : List (Family cr β)} {Ns₁ Ns₂ : List Nat} {B : Family cr β} {Nb j off : Nat}
    {v₁ : MFamVec fs Ns₁} {v₂ : MFamVec fs Ns₂} (hc : MVecC off j v₁ v₂) (v : B.Obj Nb) :
    MVecC off j (v₁.snoc v) (v₂.snoc v) := by
  induction hc with
  | here hj1 hj u rest => exact MVecC.here hj1 hj u (rest.snoc v)
  | there u _ ih => exact MVecC.there u ih

theorem MVecCdag.of_left {fs : List (Family cr β)} {Ns₁ Ns₂ : List Nat} {B : Family cr β} {Nb j off : Nat}
    {v₁ : MFamVec fs Ns₁} {v₂ : MFamVec fs Ns₂} (hc : MVecCdag off j v₁ v₂) (v : B.Obj Nb) :
    MVecCdag off j (v₁.snoc v) (v₂.snoc v) := by
  induction hc with
  | here hj1 hj u rest => exact MVecCdag.here hj1 hj u (rest.snoc v)
  | there u _ ih => exact MVecCdag.there u ih

theorem MVecAdd.of_left {fs : List (Family cr β)} {Ns : List Nat} {B : Family cr β} {Nb : Nat}
    {v₁ v₂ v₃ : MFamVec fs Ns} (hadd : MVecAdd v₁ v₂ v₃) (v : B.Obj Nb) :
    MVecAdd (v₁.snoc v) (v₂.snoc v) (v₃.snoc v) := by
  induction hadd with
  | here u₁ u₂ rest => exact MVecAdd.here u₁ u₂ (rest.snoc v)
  | there u _ ih => exact MVecAdd.there u ih

theorem MVecAdd.snoc_last {fs : List (Family cr β)} {Ns : List Nat} {B : Family cr β} {Nb : Nat}
    (vec : MFamVec fs Ns) (v₁ v₂ : B.Obj Nb) :
    MVecAdd (vec.snoc v₁) (vec.snoc v₂) (vec.snoc ((B.rmod Nb).add v₁ v₂)) := by
  induction fs generalizing Ns with
  | nil =>
    cases Ns with
    | nil => exact MVecAdd.here v₁ v₂ MFamVec.nil
    | cons _ _ => exact PEmpty.elim vec
  | cons F fs ih =>
    cases Ns with
    | nil => exact PEmpty.elim vec
    | cons N Ns => exact MVecAdd.there vec.1 (ih vec.2)

theorem MVecSmul.of_left {fs : List (Family cr β)} {Ns : List Nat} {B : Family cr β} {Nb : Nat}
    {r : R} {v₁ v₂ : MFamVec fs Ns} (hsmul : MVecSmul r v₁ v₂) (v : B.Obj Nb) :
    MVecSmul r (v₁.snoc v) (v₂.snoc v) := by
  induction hsmul with
  | here u rest => exact MVecSmul.here u (rest.snoc v)
  | there u _ ih => exact MVecSmul.there u ih

theorem MVecSmul.snoc_last {fs : List (Family cr β)} {Ns : List Nat} {B : Family cr β} {Nb : Nat}
    (r : R) (vec : MFamVec fs Ns) (v : B.Obj Nb) :
    MVecSmul r (vec.snoc v) (vec.snoc ((B.rmod Nb).smul r v)) := by
  induction fs generalizing Ns with
  | nil =>
    cases Ns with
    | nil => exact MVecSmul.here v MFamVec.nil
    | cons _ _ => exact PEmpty.elim vec
  | cons F fs ih =>
    cases Ns with
    | nil => exact PEmpty.elim vec
    | cons N Ns => exact MVecSmul.there vec.1 (ih vec.2)

theorem mFold_snoc_rel_b (fs : List (Family cr β)) (B : Family cr β)
    {N nb : Nat} {Ns : List Nat} (hNs : mFoldAdm fs Ns) (hNb : B.adm (nb + 2)) (hNb' : B.adm nb)
    (j : Nat) (hj1 : 1 ≤ j) (hj : j ≤ nb + 1)
    (d1 : L cr β N (L.sumAcc 0 Ns + nb)) (vec : MFamVec fs Ns) (v : B.Obj (nb + 2)) :
    mFoldOf (fs ++ [B]) ⟨Ns ++ [nb + 2], mFoldAdm_snoc hNs hNb,
      L.comp d1 (L.castRight (by rw [L.sumAcc_append]; simp [L.sumAcc]; omega :
        L.sumAcc 0 Ns + nb + 2 = L.sumAcc 0 (Ns ++ [nb + 2])) (L.c (L.sumAcc 0 Ns + nb) (j + L.sumAcc 0 Ns) (by omega))),
      vec.snoc v⟩ =
    mFoldOf (fs ++ [B]) ⟨Ns ++ [nb], mFoldAdm_snoc hNs hNb',
      L.castRight (by rw [L.sumAcc_append] : L.sumAcc 0 Ns + nb = L.sumAcc 0 (Ns ++ [nb])) d1,
      vec.snoc (B.act (L.c nb j (by omega)) v)⟩ := by
  have hc := MVecC.snoc_last (off := 0) hj1 hj vec v
  have hrel : mFoldOf (fs ++ [B]) ⟨Ns ++ [nb + 2], mFoldAdm_snoc hNs hNb,
      L.comp (L.castRight (by rw [L.sumAcc_append] : L.sumAcc 0 Ns + nb = L.sumAcc 0 (Ns ++ [nb])) d1)
        (L.castRight hc.sum.symm (L.c (L.sumAcc 0 (Ns ++ [nb])) (j + L.sumAcc 0 Ns) (by have := hc.bound; omega))),
      vec.snoc v⟩ =
    mFoldOf (fs ++ [B]) ⟨Ns ++ [nb], mFoldAdm_snoc hNs hNb',
      L.castRight (by rw [L.sumAcc_append] : L.sumAcc 0 Ns + nb = L.sumAcc 0 (Ns ++ [nb])) d1,
      vec.snoc (B.act (L.c nb j (by omega)) v)⟩ :=
    QuotMod.sound (MRel.rel_a (mFoldAdm_snoc hNs hNb) (j + L.sumAcc 0 Ns) hc _)
  have hcast : ∀ (X : Nat) (hX : X = L.sumAcc 0 Ns + nb)
      (h1 : X + 2 = L.sumAcc 0 (Ns ++ [nb + 2])) (h2 : L.sumAcc 0 Ns + nb + 2 = L.sumAcc 0 (Ns ++ [nb + 2]))
      (h3 : L.sumAcc 0 Ns + nb = X),
      L.comp (L.castRight h3 d1) (L.castRight h1 (L.c X (j + L.sumAcc 0 Ns) (by omega))) =
      L.comp d1 (L.castRight h2 (L.c (L.sumAcc 0 Ns + nb) (j + L.sumAcc 0 Ns) (by omega))) := by
    intro X hX h1 h2 h3; subst hX; simp only [L.castRight_rfl]
  rw [hcast (L.sumAcc 0 (Ns ++ [nb])) (by rw [L.sumAcc_append]) _ _ _] at hrel
  exact hrel

theorem mFold_snoc_rel_d (fs : List (Family cr β)) (B : Family cr β)
    {N Nb : Nat} {Ns : List Nat} (hNs : mFoldAdm fs Ns) (hNb : B.adm Nb) (hNb' : B.adm (Nb + 2))
    (j : Nat) (hj1 : 1 ≤ j) (hj : j ≤ Nb + 1)
    (d1 : L cr β N (L.sumAcc 0 Ns + (Nb + 2))) (vec : MFamVec fs Ns) (v : B.Obj Nb) :
    mFoldOf (fs ++ [B]) ⟨Ns ++ [Nb], mFoldAdm_snoc hNs hNb,
      L.comp d1 (L.castLeft (by omega : L.sumAcc 0 Ns + Nb + 2 = L.sumAcc 0 Ns + (Nb + 2))
        (L.castRight (by rw [L.sumAcc_append] :
          L.sumAcc 0 Ns + Nb = L.sumAcc 0 (Ns ++ [Nb])) (L.cdag (L.sumAcc 0 Ns + Nb) (j + L.sumAcc 0 Ns) (by omega)))),
      vec.snoc v⟩ =
    mFoldOf (fs ++ [B]) ⟨Ns ++ [Nb + 2], mFoldAdm_snoc hNs hNb',
      L.castRight (by rw [L.sumAcc_append] : L.sumAcc 0 Ns + (Nb + 2) = L.sumAcc 0 (Ns ++ [Nb + 2])) d1,
      vec.snoc (B.act (L.cdag Nb j (by omega)) v)⟩ := by
  have hc := MVecCdag.snoc_last (off := 0) hj1 hj vec v
  have hrel : mFoldOf (fs ++ [B]) ⟨Ns ++ [Nb], mFoldAdm_snoc hNs hNb,
      L.comp (L.castRight (by rw [L.sumAcc_append] : L.sumAcc 0 Ns + (Nb + 2) = L.sumAcc 0 (Ns ++ [Nb + 2])) d1)
        (L.castLeft hc.sum.symm (L.cdag (L.sumAcc 0 (Ns ++ [Nb])) (j + L.sumAcc 0 Ns) (by have := hc.bound; omega))),
      vec.snoc v⟩ =
    mFoldOf (fs ++ [B]) ⟨Ns ++ [Nb + 2], mFoldAdm_snoc hNs hNb',
      L.castRight (by rw [L.sumAcc_append] : L.sumAcc 0 Ns + (Nb + 2) = L.sumAcc 0 (Ns ++ [Nb + 2])) d1,
      vec.snoc (B.act (L.cdag Nb j (by omega)) v)⟩ :=
    QuotMod.sound (MRel.rel_b (mFoldAdm_snoc hNs hNb) (j + L.sumAcc 0 Ns) hc _)
  have hcast : ∀ (X₀ Y₀ : Nat) (hX₀ : X₀ = L.sumAcc 0 Ns + Nb) (hY₀ : Y₀ = L.sumAcc 0 Ns + (Nb + 2))
      (h1 : X₀ + 2 = Y₀) (h3 : L.sumAcc 0 Ns + (Nb + 2) = Y₀)
      (h4 : L.sumAcc 0 Ns + Nb + 2 = L.sumAcc 0 Ns + (Nb + 2)) (h5 : L.sumAcc 0 Ns + Nb = X₀),
      L.comp (L.castRight h3 d1) (L.castLeft h1 (L.cdag X₀ (j + L.sumAcc 0 Ns) (by omega))) =
      L.comp d1 (L.castLeft h4 (L.castRight h5 (L.cdag (L.sumAcc 0 Ns + Nb) (j + L.sumAcc 0 Ns) (by omega)))) := by
    intro X₀ Y₀ hX₀ hY₀ h1 h3 h4 h5
    subst hX₀; subst hY₀
    simp only [L.castLeft_rfl, L.castRight_rfl]
  rw [hcast (L.sumAcc 0 (Ns ++ [Nb])) (L.sumAcc 0 (Ns ++ [Nb + 2]))
    (by rw [L.sumAcc_append]) (by rw [L.sumAcc_append]) _ _ _ _] at hrel
  exact hrel

theorem bin_pull_cChainAt_snoc (A B : Family cr β) {N Nb : Nat} (b₁ b₂ p : Nat)
    (hb : b₂ = b₁ + Nb + 2) (hp1 : 1 ≤ p)
    (rNs : List Nat) (hOk1 : L.cChainOk b₁ p rNs) (hOk2 : L.cChainOk b₂ p rNs)
    (hNb : B.adm (Nb + 2))
    (hA1 : A.adm (L.sumAcc b₁ rNs)) (hA2 : A.adm (L.sumAcc b₁ rNs + L.twoMul rNs.length))
    (d1 : L cr β N (L.sumAcc b₂ rNs))
    (u : A.Obj (L.sumAcc b₁ rNs + L.twoMul rNs.length)) (v : B.Obj (Nb + 2))
    (heq : L.sumAcc b₂ rNs = L.sumAcc b₁ rNs + (Nb + 2) := by rw [hb, L.sumAcc_add]; omega) :
    binOf A B ⟨L.sumAcc b₁ rNs, Nb + 2, hA1, hNb,
      L.castRight heq d1, A.act (L.cChainAt b₁ p rNs hOk1) u, v⟩ =
    binOf A B ⟨L.sumAcc b₁ rNs + L.twoMul rNs.length, Nb + 2, hA2, hNb,
      L.comp d1 (L.castRight (by rw [heq]; omega :
        L.sumAcc b₂ rNs + L.twoMul rNs.length =
        L.sumAcc b₁ rNs + L.twoMul rNs.length + (Nb + 2))
        (L.cChainAt b₂ p rNs hOk2)),
      u, v⟩ := by
  induction rNs generalizing b₁ b₂ p with
  | nil =>
    dsimp only [L.sumAcc, List.length, L.twoMul, L.cChainAt] at heq ⊢
    rw [A.act_id, L.comp_castRight, L.comp_id]
    subst hb
    rfl
  | cons K rest ih =>
    have htm := L.twoMul_eq rest.length
    have heq' : L.sumAcc (b₂ + K) rest = L.sumAcc (b₁ + K) rest + (Nb + 2) := heq
    have hA1' : A.adm (L.sumAcc (b₁ + K) rest) := hA1
    have hA_mid : A.adm (L.sumAcc (b₁ + K) rest + L.twoMul rest.length) := by
      have hlen : L.twoMul (K :: rest).length = L.twoMul rest.length + 2 := rfl
      have h2 : A.adm (L.sumAcc (b₁ + K) rest + (L.twoMul rest.length + 2)) := hlen ▸ hA2
      have h2' : A.adm (L.sumAcc (b₁ + K) rest + L.twoMul rest.length + 2) := by
        simpa [Nat.add_assoc] using h2
      exact A.adm_ofGen h2' (.cdag _ 0 (by omega))
    have ih' := ih (b₁ + K) (b₂ + K) (p + K) (by omega) (by omega) hOk1.2 hOk2.2 hA1' hA_mid d1
      (A.act (L.c (L.sumAcc (b₁ + K) rest + L.twoMul rest.length) p (by have := hOk1.1; omega)) u) heq'
    have heq_r : L.sumAcc (b₂ + K) rest + L.twoMul rest.length =
        L.sumAcc (b₁ + K) rest + L.twoMul rest.length + (Nb + 2) := by rw [heq']; omega
    have ha := bin_rel_a A B
      (na := L.sumAcc (b₁ + K) rest + L.twoMul rest.length) (Nb := Nb + 2)
      (by have hlen : L.twoMul (K :: rest).length = L.twoMul rest.length + 2 := rfl
          have := hA2; rwa [hlen] at this)
      hA_mid hNb p hp1 (by have := hOk1.1; omega)
      (L.comp d1 (L.castRight heq_r (L.cChainAt (b₂ + K) (p + K) rest hOk2.2))) u v
    dsimp only [L.cChainAt]
    rw [A.act_comp, ih', ← ha]
    have hdiag : L.comp (L.comp d1 (L.castRight heq_r (L.cChainAt (cr := cr) (β := β) (b₂ + K) (p + K) rest hOk2.2)))
          (L.castRight (by omega : L.sumAcc (b₁ + K) rest + L.twoMul rest.length + (Nb + 2) + 2 =
            L.sumAcc (b₁ + K) rest + L.twoMul rest.length + 2 + (Nb + 2))
            (L.c (L.sumAcc (b₁ + K) rest + L.twoMul rest.length + (Nb + 2)) p (by have := hOk1.1; omega))) =
        L.comp d1 (L.castRight (by change L.sumAcc (b₂ + K) rest + L.twoMul rest.length + 2 = L.sumAcc (b₁ + K) rest + (L.twoMul rest.length + 2) + (Nb + 2); rw [heq']; omega :
            L.sumAcc (b₂ + K) rest + L.twoMul rest.length + 2 =
            L.sumAcc b₁ (K :: rest) + L.twoMul (K :: rest).length + (Nb + 2))
          (L.comp (L.cChainAt (b₂ + K) (p + K) rest hOk2.2)
            (L.c (L.sumAcc (b₂ + K) rest + L.twoMul rest.length) p (by have := hOk2.1; omega)))) := by
      rw [L.comp_assoc, L.comp_castMiddle]
      have hc := L.c_congr (cr := cr) (β := β) (j := p) heq_r (by have := hOk2.1; omega)
      rw [← hc, L.castLeft_castRight, L.castLeft_castLeft, L.castLeft_rfl, L.castRight_castRight, ← L.castRight_comp]
    rw [hdiag]
    rfl

end MFoldFusion

namespace L
variable {R : Type} {cr : CRing R} {β : R}

theorem c_j_om_ext (n j : Nat) (hj1 : 1 ≤ j) (hj : j ≤ n + 1) :
    comp (c (cr := cr) (β := β) (n + 1) j (by omega)) (om (n + 3)) =
    comp (om (n + 1)) (c (n + 1) (j + 1) (by omega)) := by
  unfold om
  rw [comp_assoc (c (n + 1) 1 _), cdag0_c (n + 1) (j + 1) (by omega) (by omega)]
  rw [← comp_assoc (c (n + 1) 1 _), ← comp_assoc (c (n + 1) j _)]
  have hcc : comp (c (cr := cr) (β := β) (n + 1) 1 (by omega)) (c (n + 3) (j + 2) (by omega)) =
             comp (c (n + 1) j (by omega)) (c (n + 3) 1 (by omega)) := by
    have h1 := c_c_le (cr := cr) (β := β) (n + 1) 1 (j + 2) (by omega) (by omega) (by omega)
    rw [c_idx_congr (by omega : j + 2 - 2 = j) _ _] at h1
    exact h1
  rw [hcc]

private theorem om_c_swap (M p : Nat) (hp2 : 2 ≤ p) (hp : p ≤ M + 1) :
    comp (om (cr := cr) (β := β) M) (c M p (by omega)) =
    comp (c M (p - 1) (by omega)) (om (M + 2)) := by
  cases M with
  | zero => omega
  | succ m =>
    have h := (c_j_om_ext (cr := cr) (β := β) m (p - 1) (by omega) (by omega)).symm
    have hidx : (p - 1) + 1 = p := by omega
    rw [c_idx_congr hidx (by omega) (by omega)] at h
    exact h

theorem om_comp_cChainAt (b p : Nat) (hp2 : 2 ≤ p) (Ns : List Nat)
    (h1 : cChainOk b p Ns) (h2 : cChainOk b (p - 1) Ns) (hb1 : 1 ≤ b) :
    comp (om (cr := cr) (β := β) (sumAcc b Ns)) (cChainAt b p Ns h1) =
    castRight (by omega : sumAcc b Ns + twoMul Ns.length = sumAcc b Ns + twoMul Ns.length)
      (comp (cChainAt b (p - 1) Ns h2) (om (sumAcc b Ns + twoMul Ns.length))) := by
  induction Ns generalizing b p with
  | nil =>
    dsimp only [sumAcc, List.length, twoMul, cChainAt]
    rw [comp_id, id_comp, castRight_rfl]
    simp only [Nat.add_zero]
  | cons N rest ih =>
    have htm := twoMul_eq rest.length
    have hlen : twoMul (N :: rest).length = twoMul rest.length + 2 := rfl
    have hle := le_sumAcc (b + N) rest
    have hp_sub : (p - 1) + N = (p + N) - 1 := by omega
    have h2_2 : cChainOk (b + N) ((p + N) - 1) rest := hp_sub ▸ h2.2
    have ih' := ih (b + N) (p + N) (by omega) h1.2 h2_2 (by omega)
    rw [castRight_rfl] at ih'
    dsimp only [cChainAt]
    rw [← comp_assoc, ih', comp_assoc]
    have hom := om_c_swap (cr := cr) (β := β) (sumAcc (b + N) rest + twoMul rest.length) p
      hp2 (by have := h1.1; omega)
    rw [hom, ← comp_assoc, castRight_rfl]
    have hc_eq : cChainAt (cr := cr) (β := β) (b + N) (p - 1 + N) rest h2.2 =
                 cChainAt (b + N) (p + N - 1) rest h2_2 := by
      have hsub : ∀ (q₁ q₂ : Nat) (hq : q₁ = q₂) (ha : cChainOk (b + N) q₁ rest) (hb0 : cChainOk (b + N) q₂ rest),
          cChainAt (cr := cr) (β := β) (b + N) q₁ rest ha = cChainAt (b + N) q₂ rest hb0 := by
        intro q₁ q₂ hq ha hb0; subst hq; rfl
      exact hsub (p - 1 + N) (p + N - 1) hp_sub h2.2 h2_2
    rw [← hc_eq]
    rfl

theorem cj_comp_cChainAt (b₁ b₂ p₁ p₂ j : Nat) (hb : b₂ = b₁ + 2) (hp : p₂ = p₁ + 2)
    (hj1 : 1 ≤ j) (hj2 : j ≤ p₁) (Ns : List Nat) (hp₁_bnd : p₁ ≤ b₁ + 1)
    (h1 : cChainOk b₂ p₂ Ns) (h2 : cChainOk b₁ p₁ Ns)
    (heq : sumAcc b₂ Ns = sumAcc b₁ Ns + 2 := by rw [hb, sumAcc_add]) :
    comp (c (cr := cr) (β := β) (sumAcc b₁ Ns) j (by have := le_sumAcc b₁ Ns; omega))
      (castLeft heq (cChainAt b₂ p₂ Ns h1)) =
    castRight (by omega : sumAcc b₁ Ns + twoMul Ns.length + 2 = sumAcc b₂ Ns + twoMul Ns.length)
      (comp (cChainAt b₁ p₁ Ns h2) (c (sumAcc b₁ Ns + twoMul Ns.length) j (by
        have := twoMul_eq Ns.length; have := le_sumAcc b₁ Ns; omega))) := by
  induction Ns generalizing b₁ b₂ p₁ p₂ with
  | nil =>
    dsimp only [sumAcc, List.length, twoMul, cChainAt] at heq ⊢
    subst hb
    rw [castLeft_rfl, id_comp, comp_id, castRight_rfl]
    simp only [Nat.add_zero]
  | cons N rest ih =>
    have htm := twoMul_eq rest.length
    have heq' : sumAcc (b₂ + N) rest = sumAcc (b₁ + N) rest + 2 := heq
    have h1_1 : p₂ ≤ sumAcc (b₂ + N) rest + 1 := h1.1
    have h2_1 : p₁ ≤ sumAcc (b₁ + N) rest + 1 := h2.1
    have ih' := ih (b₁ + N) (b₂ + N) (p₁ + N) (p₂ + N) (by omega) (by omega) (by omega) (by omega) h1.2 h2.2 heq'
    dsimp only [cChainAt]
    rw [← castLeft_comp, ← comp_assoc, ih', comp_castMiddle, comp_assoc]
    have hle : comp (c (cr := cr) (β := β) (sumAcc (b₁ + N) rest + twoMul rest.length) j (by
          have := le_sumAcc (b₁ + N) rest; omega))
        (castLeft (by omega : sumAcc (b₂ + N) rest + twoMul rest.length =
            sumAcc (b₁ + N) rest + twoMul rest.length + 2)
          (c (sumAcc (b₂ + N) rest + twoMul rest.length) p₂ (by omega))) =
        castRight (by omega : sumAcc (b₁ + N) rest + twoMul rest.length + 4 =
            sumAcc (b₂ + N) rest + twoMul rest.length + 2)
          (comp (c (sumAcc (b₁ + N) rest + twoMul rest.length) p₁ (by omega))
            (c (sumAcc (b₁ + N) rest + twoMul rest.length + 2) j (by
              have := le_sumAcc (b₁ + N) rest; omega))) := by
      have hc := c_congr (cr := cr) (β := β)
        (N := sumAcc (b₁ + N) rest + twoMul rest.length + 2)
        (M := sumAcc (b₂ + N) rest + twoMul rest.length)
        (by omega) (by omega : p₂ < sumAcc (b₁ + N) rest + twoMul rest.length + 2 + 2)
      rw [← hc, castLeft_castLeft, castLeft_rfl, ← castRight_comp]
      congr 1
      have hres := c_c_le (cr := cr) (β := β) (sumAcc (b₁ + N) rest + twoMul rest.length)
        j p₂ hj1 (by omega) (by omega)
      simpa [hp] using hres
    rw [hle, ← castRight_comp, ← comp_assoc]
    rfl

end L

section IteratedIso
variable {R : Type} {cr : CRing R} {β : R}

theorem adm_add_twoMul (F : Family cr β) {N : Nat} (h : F.adm N) (r : Nat) :
    F.adm (N + L.twoMul r) := by
  induction r with
  | zero => exact h
  | succ r ih => exact F.adm_add2 ih

def MFamVec.append : {fs₁ : List (Family cr β)} → {Ns₁ : List Nat} →
    MFamVec fs₁ Ns₁ → {fs₂ : List (Family cr β)} → {Ns₂ : List Nat} →
    MFamVec fs₂ Ns₂ → MFamVec (fs₁ ++ fs₂) (Ns₁ ++ Ns₂)
  | [], [], _, _, _, v₂ => v₂
  | _ :: _, _ :: _, (u, rest), _, _, v₂ => (u, MFamVec.append rest v₂)
  | [], _ :: _, e, _, _, _ => PEmpty.elim e
  | _ :: _, [], e, _, _, _ => PEmpty.elim e

theorem mFoldAdm_append {fs₁ fs₂ : List (Family cr β)} {Ns₁ Ns₂ : List Nat}
    (h₁ : mFoldAdm fs₁ Ns₁) (h₂ : mFoldAdm fs₂ Ns₂) : mFoldAdm (fs₁ ++ fs₂) (Ns₁ ++ Ns₂) := by
  induction fs₁ generalizing Ns₁ with
  | nil => cases Ns₁ with | nil => exact h₂ | cons _ _ => exact False.elim h₁
  | cons F fs₁ ih => cases Ns₁ with | nil => exact False.elim h₁ | cons N Ns₁ => exact ⟨h₁.1, ih h₁.2⟩

theorem mFoldOf_cast {fs : List (Family cr β)} {N : Nat} {Ns₁ Ns₂ : List Nat} (hEq : Ns₁ = Ns₂)
    (h1 : mFoldAdm fs Ns₁) (h2 : mFoldAdm fs Ns₂)
    (d1 : L cr β N (L.sumAcc 0 Ns₁)) (vec : MFamVec fs Ns₁) :
    mFoldOf fs ⟨Ns₁, h1, d1, vec⟩ =
    mFoldOf fs ⟨Ns₂, h2, L.castRight (by rw [hEq]) d1, MFamVec.cast hEq vec⟩ := by
  subst hEq; rfl

theorem cChainAt_comp_cdag_gen (b₁ b₂ : Nat) (Nb : Nat) (hb : b₂ = b₁ + Nb + 2) (hb1 : 1 ≤ b₁)
    (Ns : List Nat) (h1 : L.cChainOk b₂ b₁ Ns)
    (heq : L.sumAcc b₂ Ns = L.sumAcc b₁ Ns + Nb + 2 := by rw [hb, L.sumAcc_add]; omega) :
    L.comp (L.c (cr := cr) (β := β) (L.sumAcc b₁ Ns + Nb) (L.sumAcc b₁ Ns) (by
        have := L.le_sumAcc b₁ Ns; omega))
      (L.comp
        (L.castLeft (by omega : L.sumAcc b₂ Ns = L.sumAcc b₁ Ns + Nb + 2) (L.cChainAt b₂ b₁ Ns h1))
        (L.castLeft (by omega : L.sumAcc b₁ Ns + Nb + L.twoMul Ns.length + 2 = L.sumAcc b₂ Ns + L.twoMul Ns.length)
          (L.cdag (L.sumAcc b₁ Ns + Nb + L.twoMul Ns.length)
            (L.sumAcc b₁ Ns + L.twoMul Ns.length + 1)
            (by have := L.twoMul_eq Ns.length; have := L.le_sumAcc b₁ Ns; omega)))) =
    L.castLeft (by rw [L.sumAcc_add] :
        L.sumAcc (b₁ + Nb) Ns = L.sumAcc b₁ Ns + Nb)
      (L.castRight (by rw [L.sumAcc_add] :
          L.sumAcc (b₁ + Nb) Ns + L.twoMul Ns.length = L.sumAcc b₁ Ns + Nb + L.twoMul Ns.length)
        (L.cChainAt (b₁ + Nb) b₁ Ns (L.cChainOk_le (b₁ + Nb) b₁ (by omega) Ns))) := by
  induction Ns generalizing b₁ b₂ with
  | nil =>
    dsimp only [L.sumAcc, List.length, L.twoMul, L.cChainAt] at heq ⊢
    subst hb
    rw [L.castLeft_rfl, L.castLeft_rfl, L.castRight_rfl, L.id_comp, L.castLeft_rfl]
    exact L.c_cdag_adj1 (b₁ + Nb) b₁ hb1 (by omega)
  | cons N rest ih =>
    have htm := L.twoMul_eq rest.length
    have hle_b := L.le_sumAcc (b₁ + N) rest
    have heq' : L.sumAcc (b₂ + N) rest = L.sumAcc (b₁ + N) rest + Nb + 2 := heq
    have ih' := ih (b₁ + N) (b₂ + N) (by omega) (by omega) h1.2 heq'
    dsimp only [L.cChainAt, L.sumAcc, List.length, L.twoMul] at heq ⊢
    rw [← L.castLeft_comp, L.comp_assoc]
    have hle : L.comp
        (L.c (cr := cr) (β := β) (L.sumAcc (b₂ + N) rest + L.twoMul rest.length) b₁ (by have := h1.1; omega))
        (L.castLeft (by omega : L.sumAcc (b₁ + N) rest + Nb + (L.twoMul rest.length + 2) + 2 =
            L.sumAcc (b₂ + N) rest + L.twoMul rest.length + 2)
          (L.cdag (L.sumAcc (b₁ + N) rest + Nb + (L.twoMul rest.length + 2))
            (L.sumAcc (b₁ + N) rest + (L.twoMul rest.length + 2) + 1) (by omega))) =
      L.comp
        (L.castLeft (by omega : L.sumAcc (b₁ + N) rest + Nb + L.twoMul rest.length + 2 =
            L.sumAcc (b₂ + N) rest + L.twoMul rest.length)
          (L.cdag (cr := cr) (β := β) (L.sumAcc (b₁ + N) rest + Nb + L.twoMul rest.length)
            (L.sumAcc (b₁ + N) rest + L.twoMul rest.length + 1) (by omega)))
        (L.castRight (by omega : L.sumAcc (b₁ + N) rest + Nb + L.twoMul rest.length + 2 =
            L.sumAcc (b₁ + N) rest + Nb + (L.twoMul rest.length + 2))
          (L.c (cr := cr) (β := β) (L.sumAcc (b₁ + N) rest + Nb + L.twoMul rest.length) b₁ (by omega))) := by
      have hsub : ∀ (M1 M2 : Nat) (hM1 : M1 = L.sumAcc (b₁ + N) rest + Nb + L.twoMul rest.length + 2)
          (hM2 : M2 = L.sumAcc (b₂ + N) rest + L.twoMul rest.length) (hMM : M1 = M2)
          (h1a : M1 + 2 = M2 + 2) (h2a : L.sumAcc (b₁ + N) rest + Nb + L.twoMul rest.length + 2 = M2)
          (h3a : L.sumAcc (b₁ + N) rest + Nb + L.twoMul rest.length + 2 = M1),
          L.comp (L.c (cr := cr) (β := β) M2 b₁ (by omega))
            (L.castLeft h1a (L.cdag (cr := cr) (β := β) M1 (L.sumAcc (b₁ + N) rest + (L.twoMul rest.length + 2) + 1) (by omega))) =
          L.comp
            (L.castLeft h2a (L.cdag (cr := cr) (β := β) (L.sumAcc (b₁ + N) rest + Nb + L.twoMul rest.length)
              (L.sumAcc (b₁ + N) rest + L.twoMul rest.length + 1) (by omega)))
            (L.castRight h3a (L.c (cr := cr) (β := β) (L.sumAcc (b₁ + N) rest + Nb + L.twoMul rest.length) b₁ (by omega))) := by
        intro M1 M2 hM1 hM2 hMM h1a h2a h3a
        subst hM1; subst hMM
        simp only [L.castLeft_rfl, L.castRight_rfl]
        have hcc := L.c_cdag_le (cr := cr) (β := β)
          (L.sumAcc (b₁ + N) rest + Nb + L.twoMul rest.length) b₁
          (L.sumAcc (b₁ + N) rest + L.twoMul rest.length + 3)
          (by omega) (by omega) (by omega)
        rw [L.cdag_idx_congr (by omega : L.sumAcc (b₁ + N) rest + L.twoMul rest.length + 3 - 2 =
            L.sumAcc (b₁ + N) rest + L.twoMul rest.length + 1) _ _] at hcc
        exact hcc
      exact hsub (L.sumAcc (b₁ + N) rest + Nb + (L.twoMul rest.length + 2))
        (L.sumAcc (b₂ + N) rest + L.twoMul rest.length) (by omega) rfl (by omega) _ (by omega) (by omega)
    rw [hle, ← L.comp_assoc, ← L.comp_assoc]
    have hcomp_ih := congrArg (fun x => L.comp x
        (L.castRight (by omega : L.sumAcc (b₁ + N) rest + Nb + L.twoMul rest.length + 2 =
            L.sumAcc (b₁ + N) rest + Nb + (L.twoMul rest.length + 2))
          (L.c (cr := cr) (β := β) (L.sumAcc (b₁ + N) rest + Nb + L.twoMul rest.length) b₁ (by omega)))) ih'
    rw [← L.comp_assoc] at hcomp_ih
    rw [hcomp_ih]
    have hsum_nb : L.sumAcc (b₁ + N + Nb) rest = L.sumAcc (b₁ + N) rest + Nb := L.sumAcc_add _ _ _
    have hfin : L.comp
        (L.castLeft hsum_nb
          (L.castRight (by rw [hsum_nb] :
              L.sumAcc (b₁ + N + Nb) rest + L.twoMul rest.length =
              L.sumAcc (b₁ + N) rest + Nb + L.twoMul rest.length)
            (L.cChainAt (cr := cr) (β := β) (b₁ + N + Nb) (b₁ + N) rest
              (L.cChainOk_le (b₁ + N + Nb) (b₁ + N) (by omega) rest))))
        (L.castRight (by omega : L.sumAcc (b₁ + N) rest + Nb + L.twoMul rest.length + 2 =
            L.sumAcc (b₁ + N) rest + Nb + (L.twoMul rest.length + 2))
          (L.c (cr := cr) (β := β) (L.sumAcc (b₁ + N) rest + Nb + L.twoMul rest.length) b₁ (by omega))) =
      L.castLeft (by rw [show b₁ + Nb + N = b₁ + N + Nb by omega, hsum_nb] :
          L.sumAcc (b₁ + Nb + N) rest = L.sumAcc (b₁ + N) rest + Nb)
        (L.castRight (by rw [show b₁ + Nb + N = b₁ + N + Nb by omega, hsum_nb] :
            L.sumAcc (b₁ + Nb + N) rest + (L.twoMul rest.length + 2) =
            L.sumAcc (b₁ + N) rest + Nb + (L.twoMul rest.length + 2))
          (L.comp
            (L.cChainAt (cr := cr) (β := β) (b₁ + Nb + N) (b₁ + N) rest
              (L.cChainOk_le (b₁ + Nb + N) (b₁ + N) (by omega) rest))
            (L.c (cr := cr) (β := β) (L.sumAcc (b₁ + Nb + N) rest + L.twoMul rest.length) b₁ (by
              have := L.le_sumAcc (b₁ + Nb + N) rest; omega)))) := by
      have hsub : ∀ (a₁ a₂ : Nat) (ha : a₁ = a₂) (Y : Nat) (hXY : L.sumAcc a₂ rest = Y)
          (hc1 : L.cChainOk a₁ (b₁ + N) rest) (hc2 : L.cChainOk a₂ (b₁ + N) rest)
          (h1a : L.sumAcc a₁ rest + L.twoMul rest.length = Y + L.twoMul rest.length)
          (h1b : L.sumAcc a₁ rest = Y)
          (h2a : Y + L.twoMul rest.length + 2 = Y + (L.twoMul rest.length + 2))
          (h3a : L.sumAcc a₂ rest + (L.twoMul rest.length + 2) = Y + (L.twoMul rest.length + 2))
          (hb2_le : b₁ ≤ L.sumAcc a₂ rest),
          L.comp (L.castLeft h1b (L.castRight h1a (L.cChainAt (cr := cr) (β := β) a₁ (b₁ + N) rest hc1)))
            (L.castRight h2a (L.c (cr := cr) (β := β) (Y + L.twoMul rest.length) b₁ (by omega))) =
          L.castLeft hXY (L.castRight h3a (L.comp
            (L.cChainAt (cr := cr) (β := β) a₂ (b₁ + N) rest hc2)
            (L.c (cr := cr) (β := β) (L.sumAcc a₂ rest + L.twoMul rest.length) b₁ (by omega)))) := by
        intro a₁ a₂ ha Y hXY hc1 hc2 h1a h1b h2a h3a hb2_le
        subst ha; subst hXY
        simp only [L.castLeft_rfl, L.castRight_rfl]
      exact hsub (b₁ + N + Nb) (b₁ + Nb + N) (by omega) (L.sumAcc (b₁ + N) rest + Nb) _
        _ _ _ _ _ _ (by have := L.le_sumAcc (b₁ + Nb + N) rest; omega)
    exact hfin

theorem mFoldOf_snoc_castNb (fs : List (Family cr β)) (B : Family cr β)
    {N Nb₁ Nb₂ : Nat} {Ns : List Nat} (hNb_eq : Nb₁ = Nb₂)
    (hNs : mFoldAdm fs Ns) (hNb₁ : B.adm Nb₁) (hNb₂ : B.adm Nb₂)
    (d1 : L cr β N (L.sumAcc 0 (Ns ++ [Nb₁]))) (vec : MFamVec fs Ns) (v : B.Obj Nb₁) :
    mFoldOf (fs ++ [B]) ⟨Ns ++ [Nb₁], mFoldAdm_snoc hNs hNb₁, d1, vec.snoc v⟩ =
    mFoldOf (fs ++ [B]) ⟨Ns ++ [Nb₂], mFoldAdm_snoc hNs hNb₂,
      L.castRight (by rw [hNb_eq]) d1, vec.snoc (hNb_eq ▸ v)⟩ := by
  subst hNb_eq; rfl

def snocPullWord (fs : List (Family cr β)) (B : Family cr β)
    {N N'A Nb : Nat} (hNb : B.adm Nb) {Ns : List Nat} (hNs : mFoldAdm fs Ns)
    (d : L cr β N (N'A + Nb)) (vec : MFamVec fs Ns) (uB : B.Obj Nb)
    (w : Word N'A (L.sumAcc 0 Ns)) : MObj (fs ++ [B]) N :=
  mFoldOf (fs ++ [B])
    ⟨Ns ++ [Nb + L.twoMul (rWord w)],
      mFoldAdm_snoc hNs (adm_add_twoMul B hNb (rWord w)),
      L.comp d (L.castRight (by
          rw [L.sumAcc_append]; simp [L.sumAcc]; have := L.twoMul_eq (rWord w); omega)
        (rhoWord w Nb)),
      vec.snoc (B.act (L.cdag0Pow Nb (rWord w)) uB)⟩

theorem snocPullWord_append (fs : List (Family cr β)) (B : Family cr β)
    {N A C Nb : Nat} (hNb : B.adm Nb) {Ns : List Nat} (hNs : mFoldAdm fs Ns)
    (d : L cr β N (A + Nb)) (vec : MFamVec fs Ns) (uB : B.Obj Nb)
    (w₁ : Word A C) (w₂ : Word C (L.sumAcc 0 Ns)) :
    snocPullWord fs B hNb hNs d vec uB (w₁.append w₂) =
    snocPullWord fs B (adm_add_twoMul B hNb (rWord w₁)) hNs
      (L.comp d (L.castRight (by have := L.twoMul_eq (rWord w₁); omega :
        C + Nb + L.twoMul (rWord w₁) = C + (Nb + L.twoMul (rWord w₁))) (rhoWord w₁ Nb)))
      vec (B.act (L.cdag0Pow Nb (rWord w₁)) uB) w₂ := by
  have hr : rWord (w₁.append w₂) = rWord w₁ + rWord w₂ := rWord_append w₁ w₂
  have h1 := L.twoMul_eq (rWord w₁)
  have h2 := L.twoMul_eq (rWord w₂)
  have h3 := L.twoMul_eq (rWord (w₁.append w₂))
  rw [hr] at h3
  have hNb_eq : Nb + L.twoMul (rWord (w₁.append w₂)) = Nb + L.twoMul (rWord w₁) + L.twoMul (rWord w₂) := by
    rw [hr]; omega
  dsimp only [snocPullWord]
  have hm := mFoldOf_snoc_castNb fs B hNb_eq hNs
    (adm_add_twoMul B hNb (rWord (w₁.append w₂)))
    (adm_add_twoMul B (adm_add_twoMul B hNb (rWord w₁)) (rWord w₂))
    (L.comp d (L.castRight (by rw [L.sumAcc_append]; simp [L.sumAcc]; omega) (rhoWord (w₁.append w₂) Nb)))
    vec (B.act (L.cdag0Pow Nb (rWord (w₁.append w₂))) uB)
  rw [hm]
  have hcdag : hNb_eq ▸ B.act (L.cdag0Pow Nb (rWord (w₁.append w₂))) uB =
      B.act (L.cdag0Pow (Nb + L.twoMul (rWord w₁)) (rWord w₂)) (B.act (L.cdag0Pow Nb (rWord w₁)) uB) := by
    have hcd3 : ∀ (k₁ : Nat) (hk : k₁ = rWord w₁ + rWord w₂)
        (hN : Nb + L.twoMul k₁ = Nb + L.twoMul (rWord w₁) + L.twoMul (rWord w₂)),
        hN ▸ B.act (L.cdag0Pow (cr := cr) (β := β) Nb k₁) uB =
        B.act (L.cdag0Pow (Nb + L.twoMul (rWord w₁)) (rWord w₂)) (B.act (L.cdag0Pow Nb (rWord w₁)) uB) := by
      intro k₁ hk hN
      subst k₁
      have hcast_act : ∀ (A0 B0 : Nat) (h : A0 = B0) (x : L cr β A0 Nb),
          h ▸ B.act x uB = B.act (L.castLeft h x) uB := by
        intro A0 B0 h x; subst h; rfl
      rw [hcast_act _ _ hN, ← cdag0Pow_add Nb (rWord w₁) (rWord w₂)]
      rw [L.castLeft_comp, L.castLeft_castLeft, L.castLeft_rfl, B.act_comp]
    exact hcd3 (rWord (w₁.append w₂)) hr hNb_eq
  rw [hcdag]
  congr 1; congr 1
  have hsub : ∀ (M₁ K₁ K₂ : Nat) (hM₁ : M₁ = Nb + L.twoMul (rWord w₁))
      (hKK : K₁ = K₂)
      (h1a : L.sumAcc 0 Ns + Nb + L.twoMul (rWord (w₁.append w₂)) = K₁)
      (h3a : C + Nb + L.twoMul (rWord w₁) = C + M₁)
      (h4a : L.sumAcc 0 Ns + M₁ + L.twoMul (rWord w₂) = K₂),
      L.castRight hKK (L.comp d (L.castRight h1a (rhoWord (w₁.append w₂) Nb))) =
      L.comp (L.comp d (L.castRight h3a (rhoWord w₁ Nb)))
        (L.castRight h4a (rhoWord w₂ M₁)) := by
    intro M₁ K₁ K₂ hM₁ hKK h1a h3a h4a
    subst hM₁; subst hKK
    rw [L.castRight_rfl, rhoWord_append, L.castRight_castRight, L.comp_castRight]
    rw [← L.comp_assoc, L.comp_castRight]
    rw [L.comp_castRight (x := d), L.comp_castMiddle]
  exact hsub (Nb + L.twoMul (rWord w₁))
    (L.sumAcc 0 (Ns ++ [Nb + L.twoMul (rWord (w₁.append w₂))]))
    (L.sumAcc 0 (Ns ++ [Nb + L.twoMul (rWord w₁) + L.twoMul (rWord w₂)]))
    rfl (by rw [hNb_eq])
    (by rw [L.sumAcc_append]; simp [L.sumAcc]; omega)
    (by omega)
    (by rw [L.sumAcc_append]; simp [L.sumAcc]; omega)

theorem snocPullWord_congr_word (fs : List (Family cr β)) (B : Family cr β)
    {N A C Nb : Nat} (hNb : B.adm Nb) {Ns : List Nat} (hNs : mFoldAdm fs Ns)
    (d : L cr β N (A + Nb)) (vec : MFamVec fs Ns) (uB : B.Obj Nb)
    {w₁ w₂ : Word A C} (hr : rWord w₁ = rWord w₂)
    (hrho : rhoWord (cr := cr) (β := β) w₁ Nb =
      L.castRight (by rw [hr]) (rhoWord w₂ Nb))
    (wR : Word C (L.sumAcc 0 Ns)) :
    snocPullWord fs B hNb hNs d vec uB (w₁.append wR) =
    snocPullWord fs B hNb hNs d vec uB (w₂.append wR) := by
  rw [snocPullWord_append, snocPullWord_append]
  have hsub : ∀ (r₁ r₂ : Nat) (hr' : r₁ = r₂)
      (hNb1 : B.adm (Nb + L.twoMul r₁)) (hNb2 : B.adm (Nb + L.twoMul r₂))
      (rw1 : L cr β (A + Nb) (C + (Nb + L.twoMul r₁)))
      (rw2 : L cr β (A + Nb) (C + (Nb + L.twoMul r₂)))
      (hrw : rw1 = L.castRight (by rw [hr']) rw2)
      (cd1 : L cr β (Nb + L.twoMul r₁) Nb) (cd2 : L cr β (Nb + L.twoMul r₂) Nb)
      (hcd : cd1 = L.castLeft (by rw [hr']) cd2),
      snocPullWord fs B hNb1 hNs (L.comp d rw1) vec (B.act cd1 uB) wR =
      snocPullWord fs B hNb2 hNs (L.comp d rw2) vec (B.act cd2 uB) wR := by
    intro r₁ r₂ hr' hNb1 hNb2 rw1 rw2 hrw cd1 cd2 hcd
    subst hr'; subst hrw; subst hcd
    rfl
  have hcd_eq : ∀ (a b : Nat) (hab : a = b),
      L.cdag0Pow (cr := cr) (β := β) Nb a = L.castLeft (by rw [hab]) (L.cdag0Pow Nb b) := by
    intro a b hab; subst hab; rfl
  refine hsub (rWord w₁) (rWord w₂) hr _ _ _ _ ?_ _ _ (hcd_eq (rWord w₁) (rWord w₂) hr)
  rw [hrho, L.castRight_castRight, L.castRight_castRight]

def snocPullExpr (fs : List (Family cr β)) (B : Family cr β)
    {N N'A Nb : Nat} (hNb : B.adm Nb) {Ns : List Nat} (hNs : mFoldAdm fs Ns)
    (d : L cr β N (N'A + Nb)) (vec : MFamVec fs Ns) (uB : B.Obj Nb)
    (e : ModExpr R (Word N'A (L.sumAcc 0 Ns))) : MObj (fs ++ [B]) N :=
  QuotMod.evalExpr QuotMod.rmod (snocPullWord fs B hNb hNs d vec uB) e

private theorem snocPullWord_smul (fs : List (Family cr β)) (B : Family cr β)
    {N N'A Nb : Nat} (hNb : B.adm Nb) {Ns : List Nat} (hNs : mFoldAdm fs Ns)
    (r : R) (d : L cr β N (N'A + Nb)) (vec : MFamVec fs Ns) (uB : B.Obj Nb)
    (w : Word N'A (L.sumAcc 0 Ns)) :
    snocPullWord fs B hNb hNs ((L.rmod N (N'A + Nb)).smul r d) vec uB w =
    (QuotMod.rmod (cr := cr) (α := MGen (fs ++ [B]) N) (rel := MRel (fs ++ [B]) N)).smul r
      (snocPullWord fs B hNb hNs d vec uB w) := by
  dsimp only [snocPullWord, mFoldOf]
  rw [L.comp_smul_left]
  exact QuotMod.sound (MRel.lin_diag_smul _ r _ _)

private theorem snocPullWord_add (fs : List (Family cr β)) (B : Family cr β)
    {N N'A Nb : Nat} (hNb : B.adm Nb) {Ns : List Nat} (hNs : mFoldAdm fs Ns)
    (d₁ d₂ : L cr β N (N'A + Nb)) (vec : MFamVec fs Ns) (uB : B.Obj Nb)
    (w : Word N'A (L.sumAcc 0 Ns)) :
    snocPullWord fs B hNb hNs ((L.rmod N (N'A + Nb)).add d₁ d₂) vec uB w =
    (QuotMod.rmod (cr := cr) (α := MGen (fs ++ [B]) N) (rel := MRel (fs ++ [B]) N)).add
      (snocPullWord fs B hNb hNs d₁ vec uB w) (snocPullWord fs B hNb hNs d₂ vec uB w) := by
  dsimp only [snocPullWord, mFoldOf]
  rw [L.comp_add_left]
  exact QuotMod.sound (MRel.lin_diag_add _ _ _ _)

private theorem snocPullWord_zero (fs : List (Family cr β)) (B : Family cr β)
    {N N'A Nb : Nat} (hNb : B.adm Nb) {Ns : List Nat} (hNs : mFoldAdm fs Ns)
    (vec : MFamVec fs Ns) (uB : B.Obj Nb)
    (w : Word N'A (L.sumAcc 0 Ns)) :
    snocPullWord fs B hNb hNs (L.rmod N (N'A + Nb)).zero vec uB w =
    (QuotMod.rmod (cr := cr) (α := MGen (fs ++ [B]) N) (rel := MRel (fs ++ [B]) N)).zero := by
  have h := snocPullWord_smul fs B hNb hNs cr.zero (L.rmod N (N'A + Nb)).zero vec uB w
  rw [(L.rmod N (N'A + Nb)).zero_smul] at h
  -- Actually easier: d + 0 = d or 0 = 0 • x! Wait: zero_smul in RMod!
  exact ((QuotMod.rmod (cr := cr) (α := MGen (fs ++ [B]) N) (rel := MRel (fs ++ [B]) N)).zero_smul _).symm.trans h.symm |>.symm

private theorem snocPullExpr_wrapLeft (fs : List (Family cr β)) (B : Family cr β)
    {N A C Nb : Nat} (hNb : B.adm Nb) {Ns : List Nat} (hNs : mFoldAdm fs Ns)
    (d : L cr β N (A + Nb)) (vec : MFamVec fs Ns) (uB : B.Obj Nb)
    (w₁ : Word A C) (e : ModExpr R (Word C (L.sumAcc 0 Ns))) :
    snocPullExpr fs B hNb hNs d vec uB (exprWrapWord w₁ (.nil (L.sumAcc 0 Ns)) e) =
    snocPullExpr fs B (adm_add_twoMul B hNb (rWord w₁)) hNs
      (L.comp d (L.castRight (by have := L.twoMul_eq (rWord w₁); omega :
        C + Nb + L.twoMul (rWord w₁) = C + (Nb + L.twoMul (rWord w₁))) (rhoWord w₁ Nb)))
      vec (B.act (L.cdag0Pow Nb (rWord w₁)) uB) e := by
  induction e with
  | zero => rfl
  | of w =>
    dsimp only [snocPullExpr, exprWrapWord, QuotMod.evalExpr]
    rw [Word.append_nil]
    exact snocPullWord_append fs B hNb hNs d vec uB w₁ w
  | add x y ihx ihy =>
    dsimp only [snocPullExpr, exprWrapWord, QuotMod.evalExpr] at ihx ihy ⊢
    rw [ihx, ihy]
  | neg x ih =>
    dsimp only [snocPullExpr, exprWrapWord, QuotMod.evalExpr] at ih ⊢
    rw [ih]
  | smul r x ih =>
    dsimp only [snocPullExpr, exprWrapWord, QuotMod.evalExpr] at ih ⊢
    rw [ih]

private theorem snocPullExpr_wrapSplit (fs : List (Family cr β)) (B : Family cr β)
    {N N'A A C Nb : Nat} (hNb : B.adm Nb) {Ns : List Nat} (hNs : mFoldAdm fs Ns)
    (d : L cr β N (N'A + Nb)) (vec : MFamVec fs Ns) (uB : B.Obj Nb)
    (w₁ : Word N'A A) (w₂ : Word C (L.sumAcc 0 Ns)) (e : ModExpr R (Word A C)) :
    snocPullExpr fs B hNb hNs d vec uB (exprWrapWord w₁ w₂ e) =
    snocPullExpr fs B hNb hNs d vec uB (exprWrapWord w₁ (.nil (L.sumAcc 0 Ns)) (exprWrapWord (.nil A) w₂ e)) := by
  induction e with
  | zero => rfl
  | of w =>
    dsimp only [snocPullExpr, exprWrapWord, QuotMod.evalExpr, Word.append]
    rw [Word.append_nil]
  | add x y ihx ihy =>
    dsimp only [snocPullExpr, exprWrapWord, QuotMod.evalExpr] at ihx ihy ⊢
    rw [ihx, ihy]
  | neg x ih =>
    dsimp only [snocPullExpr, exprWrapWord, QuotMod.evalExpr] at ih ⊢
    rw [ih]
  | smul r x ih =>
    dsimp only [snocPullExpr, exprWrapWord, QuotMod.evalExpr] at ih ⊢
    rw [ih]

private theorem cdag0Pow_cast_eq {R : Type} {cr : CRing R} {β : R} (F : Family cr β)
    {Nb m₁ m₂ : Nat} (hm : m₁ = m₂) (h1 : Nb + L.twoMul m₁ = Nb + L.twoMul m₂) (u : F.Obj Nb) :
    h1 ▸ F.act (L.cdag0Pow Nb m₁) u = F.act (L.cdag0Pow Nb m₂) u := by
  subst hm; rfl

private theorem mFold_snoc_c_cdag0Pow_last (fs : List (Family cr β)) (B : Family cr β)
    {N Nb k : Nat} {Ns : List Nat} (hNs : mFoldAdm fs Ns) (hNb : B.adm Nb)
    (d1 : L cr β N (L.sumAcc 0 Ns + (Nb + L.twoMul k + 2)))
    (vec : MFamVec fs Ns) (uB : B.Obj Nb) :
    mFoldOf (fs ++ [B])
      ⟨Ns ++ [Nb + L.twoMul (k + 2)], mFoldAdm_snoc hNs (adm_add_twoMul B hNb (k + 2)),
        L.comp d1 (L.castRight (by rw [L.sumAcc_append]; simp [L.sumAcc]; change L.sumAcc 0 Ns + (Nb + L.twoMul k + 2) + 2 = L.sumAcc 0 Ns + (Nb + (L.twoMul k + 2 + 2)); omega)
          (L.c (L.sumAcc 0 Ns + (Nb + L.twoMul k + 2)) ((k + 1) + L.sumAcc 0 Ns) (by have := L.twoMul_eq k; omega))),
        vec.snoc (B.act (L.cdag0Pow Nb (k + 2)) uB)⟩ =
    mFoldOf (fs ++ [B])
      ⟨Ns ++ [Nb + L.twoMul k + 2], mFoldAdm_snoc hNs (B.adm_add2 (adm_add_twoMul B hNb k)),
        L.castRight (by rw [L.sumAcc_append]) d1,
        vec.snoc (B.act (L.comp (L.cdag (Nb + L.twoMul k) (Nb + k + 1) (by have := L.twoMul_eq k; omega)) (L.cdag0Pow Nb k)) uB)⟩ := by
  have htm := L.twoMul_eq k
  have hnb_eq : Nb + L.twoMul (k + 2) = Nb + L.twoMul k + 2 + 2 := by
    change Nb + (L.twoMul k + 2 + 2) = Nb + L.twoMul k + 2 + 2; omega
  have hnb_adm2 : B.adm (Nb + L.twoMul k + 2 + 2) := hnb_eq ▸ adm_add_twoMul B hNb (k + 2)
  have hnb_adm1 : B.adm (Nb + L.twoMul k + 2) := B.adm_add2 (adm_add_twoMul B hNb k)
  have hm := mFoldOf_snoc_castNb fs B hnb_eq hNs (adm_add_twoMul B hNb (k + 2)) hnb_adm2
    (L.comp d1 (L.castRight (by rw [L.sumAcc_append]; simp [L.sumAcc]; change L.sumAcc 0 Ns + (Nb + L.twoMul k + 2) + 2 = L.sumAcc 0 Ns + (Nb + (L.twoMul k + 2 + 2)); omega)
      (L.c (L.sumAcc 0 Ns + (Nb + L.twoMul k + 2)) ((k + 1) + L.sumAcc 0 Ns) (by omega))))
    vec (B.act (L.cdag0Pow Nb (k + 2)) uB)
  rw [L.castRight_comp, L.castRight_castRight] at hm
  rw [hm]
  have hp := mFold_snoc_rel_b fs B hNs hnb_adm2 hnb_adm1 (k + 1) (by omega) (by omega) d1 vec
    (hnb_eq ▸ B.act (L.cdag0Pow Nb (k + 2)) uB)
  rw [hp]
  have hvec : B.act (L.c (Nb + L.twoMul k + 2) (k + 1) (by omega)) (hnb_eq ▸ B.act (L.cdag0Pow Nb (k + 2)) uB) =
      B.act (L.comp (L.cdag (Nb + L.twoMul k) (Nb + k + 1) (by omega)) (L.cdag0Pow Nb k)) uB := by
    have hvec_sub : ∀ (X : Nat) (hX : X = Nb + L.twoMul k + 2 + 2)
        (cd : L cr β X Nb) (hcd : cd = L.castLeft hX.symm (L.cdag0Pow Nb (k + 2))),
        B.act (L.c (cr := cr) (β := β) (Nb + L.twoMul k + 2) (k + 1) (by omega)) (hX ▸ B.act cd uB) =
        B.act (L.comp (L.cdag (Nb + L.twoMul k) (Nb + k + 1) (by omega)) (L.cdag0Pow Nb k)) uB := by
      intro X hX cd hcd
      subst hX; subst hcd
      rw [L.castLeft_rfl, ← B.act_comp, (L.cdag_last_cdag0Pow Nb k).symm]
    exact hvec_sub (Nb + L.twoMul (k + 2)) hnb_eq (L.cdag0Pow Nb (k + 2)) rfl
  rw [hvec]

private theorem mFold_snoc_c_cdag0Pow_1 (fs : List (Family cr β)) (B : Family cr β)
    {N Nb k : Nat} {Ns : List Nat} (hNs : mFoldAdm fs Ns) (hNb : B.adm Nb)
    (d1 : L cr β N (L.sumAcc 0 Ns + (Nb + L.twoMul k + 2)))
    (vec : MFamVec fs Ns) (uB : B.Obj Nb) :
    mFoldOf (fs ++ [B])
      ⟨Ns ++ [Nb + L.twoMul (k + 2)], mFoldAdm_snoc hNs (adm_add_twoMul B hNb (k + 2)),
        L.comp d1 (L.castRight (by rw [L.sumAcc_append]; simp [L.sumAcc]; change L.sumAcc 0 Ns + (Nb + L.twoMul k + 2) + 2 = L.sumAcc 0 Ns + (Nb + (L.twoMul k + 2 + 2)); omega)
          (L.c (L.sumAcc 0 Ns + (Nb + L.twoMul k + 2)) ((Nb + k + 3) + L.sumAcc 0 Ns) (by have := L.twoMul_eq k; omega))),
        vec.snoc (B.act (L.cdag0Pow Nb (k + 2)) uB)⟩ =
    mFoldOf (fs ++ [B])
      ⟨Ns ++ [Nb + L.twoMul k + 2], mFoldAdm_snoc hNs (B.adm_add2 (adm_add_twoMul B hNb k)),
        L.castRight (by rw [L.sumAcc_append]) d1,
        vec.snoc (B.act (L.comp (L.cdag (Nb + L.twoMul k) (k + 1) (by have := L.twoMul_eq k; omega)) (L.cdag0Pow Nb k)) uB)⟩ := by
  have htm := L.twoMul_eq k
  have hnb_eq : Nb + L.twoMul (k + 2) = Nb + L.twoMul k + 2 + 2 := by
    change Nb + (L.twoMul k + 2 + 2) = Nb + L.twoMul k + 2 + 2; omega
  have hnb_adm2 : B.adm (Nb + L.twoMul k + 2 + 2) := hnb_eq ▸ adm_add_twoMul B hNb (k + 2)
  have hnb_adm1 : B.adm (Nb + L.twoMul k + 2) := B.adm_add2 (adm_add_twoMul B hNb k)
  have hm := mFoldOf_snoc_castNb fs B hnb_eq hNs (adm_add_twoMul B hNb (k + 2)) hnb_adm2
    (L.comp d1 (L.castRight (by rw [L.sumAcc_append]; simp [L.sumAcc]; change L.sumAcc 0 Ns + (Nb + L.twoMul k + 2) + 2 = L.sumAcc 0 Ns + (Nb + (L.twoMul k + 2 + 2)); omega)
      (L.c (L.sumAcc 0 Ns + (Nb + L.twoMul k + 2)) ((Nb + k + 3) + L.sumAcc 0 Ns) (by omega))))
    vec (B.act (L.cdag0Pow Nb (k + 2)) uB)
  rw [L.castRight_comp, L.castRight_castRight] at hm
  rw [hm]
  have hp := mFold_snoc_rel_b fs B hNs hnb_adm2 hnb_adm1 (Nb + k + 3) (by omega) (by omega) d1 vec
    (hnb_eq ▸ B.act (L.cdag0Pow Nb (k + 2)) uB)
  rw [hp]
  have hvec : B.act (L.c (Nb + L.twoMul k + 2) (Nb + k + 3) (by omega)) (hnb_eq ▸ B.act (L.cdag0Pow Nb (k + 2)) uB) =
      B.act (L.comp (L.cdag (Nb + L.twoMul k) (k + 1) (by omega)) (L.cdag0Pow Nb k)) uB := by
    have hvec_sub : ∀ (X : Nat) (hX : X = Nb + L.twoMul k + 2 + 2)
        (cd : L cr β X Nb) (hcd : cd = L.castLeft hX.symm (L.cdag0Pow Nb (k + 2))),
        B.act (L.c (cr := cr) (β := β) (Nb + L.twoMul k + 2) (Nb + k + 3) (by omega)) (hX ▸ B.act cd uB) =
        B.act (L.comp (L.cdag (Nb + L.twoMul k) (k + 1) (by omega)) (L.cdag0Pow Nb k)) uB := by
      intro X hX cd hcd
      subst hX; subst hcd
      rw [L.castLeft_rfl, ← B.act_comp, L.cdag_1_cdag0Pow]
    exact hvec_sub (Nb + L.twoMul (k + 2)) hnb_eq (L.cdag0Pow Nb (k + 2)) rfl
  rw [hvec]

private theorem snocPullExpr_rel_25h_0 (fs : List (Family cr β)) (B : Family cr β)
    {N A Nb : Nat} (hNb : B.adm Nb) {Ns : List Nat} (hNs : mFoldAdm fs Ns)
    (d : L cr β N (A + Nb)) (vec : MFamVec fs Ns) (uB : B.Obj Nb)
    (wR : Word A (L.sumAcc 0 Ns)) :
    snocPullExpr fs B hNb hNs d vec uB (exprWrapWord (.nil A) wR (.of (w2 (.c A 0 (by omega)) (.cdag A 0 (by omega))))) =
    snocPullExpr fs B hNb hNs d vec uB (exprWrapWord (.nil A) wR (.smul β (.of (.nil A)))) := by
  dsimp only [snocPullExpr, exprWrapWord, QuotMod.evalExpr, Word.append]
  let k := rWord wR
  let S := L.sumAcc 0 Ns
  let wL := Word.append (w2 (.c A 0 (by omega)) (.cdag A 0 (by omega))) wR
  have htm := L.twoMul_eq k
  have htmL := L.twoMul_eq (rWord wL)
  have hrL : rWord wL = k + 2 := by
    dsimp only [wL]; rw [rWord_append]; simp [w2, rWord, rGen, k]; omega
  have hNbL : Nb + L.twoMul (rWord wL) = Nb + L.twoMul (k + 2) := by rw [hrL]
  dsimp only [snocPullWord]
  have hmL := mFoldOf_snoc_castNb fs B hNbL hNs
    (adm_add_twoMul B hNb (rWord wL))
    (adm_add_twoMul B hNb (k + 2))
    (L.comp d (L.castRight (by rw [L.sumAcc_append]; simp [L.sumAcc]; omega :
      L.sumAcc 0 Ns + Nb + L.twoMul (rWord wL) = L.sumAcc 0 (Ns ++ [Nb + L.twoMul (rWord wL)]))
      (rhoWord wL Nb)))
    vec (B.act (L.cdag0Pow Nb (rWord wL)) uB)
  rw [hmL]
  rw [cdag0Pow_cast_eq B hrL hNbL uB]
  have hdiagL : L.castRight (by rw [hNbL])
      (L.comp d (L.castRight (by rw [L.sumAcc_append]; simp [L.sumAcc]; omega :
        L.sumAcc 0 Ns + Nb + L.twoMul (rWord wL) = L.sumAcc 0 (Ns ++ [Nb + L.twoMul (rWord wL)]))
        (rhoWord wL Nb))) =
    L.comp (L.comp (L.comp d (L.castRight (by omega : S + Nb + L.twoMul k = S + (Nb + L.twoMul k)) (rhoWord wR Nb)))
        (L.c (cr := cr) (β := β) (S + (Nb + L.twoMul k)) ((Nb + k + 1) + S) (by omega)))
      (L.castRight (by rw [L.sumAcc_append]; simp [L.sumAcc]; change S + (Nb + L.twoMul k + 2) + 2 = S + (Nb + (L.twoMul k + 2 + 2)); omega :
          S + (Nb + L.twoMul k + 2) + 2 = L.sumAcc 0 (Ns ++ [Nb + L.twoMul (k + 2)]))
        (L.c (cr := cr) (β := β) (S + (Nb + L.twoMul k + 2)) ((k + 1) + S) (by omega))) := by
    dsimp only [wL]
    rw [rhoWord_append, rhoWord_25h_0, L.castRight_castRight]
    have hr2 : rWord (w2 (.c A 0 (by omega)) (.cdag A 0 (by omega))) = 2 := by simp [w2, rWord, rGen]
    have hcom1 := commutation_rho_c (cr := cr) (β := β) wR (Nb + 2) 1 (by omega) (by omega)
    have hcom2 := commutation_rho_c (cr := cr) (β := β) wR Nb (Nb + 1) (by omega) (by omega)
    have hsub : ∀ (M1 M1' M2 : Nat) (hM1 : M1 = Nb + 4) (hM1' : M1' = A + Nb + 4)
        (hM2 : M2 = L.sumAcc 0 (Ns ++ [Nb + L.twoMul (k + 2)]))
        (h2 : A + Nb + 4 = M1') (h3 : A + M1 = M1')
        (h4 : S + M1 + L.twoMul k = M2) (h5 : M2 = L.sumAcc 0 (Ns ++ [Nb + L.twoMul (k + 2)])),
        L.castRight h5
          (L.comp d (L.castRight h4
            (L.comp (L.castRight h2 (L.comp (L.c (cr := cr) (β := β) (A + Nb) (A + Nb + 1) (by omega)) (L.c (A + Nb + 2) (A + 1) (by omega))))
              (L.castLeft h3 (rhoWord wR M1))))) =
        L.comp (L.comp (L.comp d (L.castRight (by omega : S + Nb + L.twoMul k = S + (Nb + L.twoMul k)) (rhoWord wR Nb)))
            (L.c (cr := cr) (β := β) (S + (Nb + L.twoMul k)) ((Nb + k + 1) + S) (by omega)))
          (L.castRight (by rw [L.sumAcc_append]; simp [L.sumAcc]; change S + (Nb + L.twoMul k + 2) + 2 = S + (Nb + (L.twoMul k + 2 + 2)); omega :
              S + (Nb + L.twoMul k + 2) + 2 = L.sumAcc 0 (Ns ++ [Nb + L.twoMul (k + 2)]))
            (L.c (cr := cr) (β := β) (S + (Nb + L.twoMul k + 2)) ((k + 1) + S) (by omega))) := by
      intro M1 M1' M2 hM1 hM1' hM2 h2 h3 h4 h5
      subst hM1; subst hM1'; subst hM2
      simp only [L.castRight_castRight, L.comp_castRight, L.comp_castMiddle, L.castLeft_rfl]
      have hcast_pair : ∀ {N0 B1 B2 C0 : Nat} (ha : B1 = C0) (hb : B2 = C0) (hab : B1 = B2)
          (x : L cr β N0 B1) (y : L cr β N0 B2), L.castRight hab x = y → L.castRight ha x = L.castRight hb y := by
        intro N0 B1 B2 C0 ha hb hab x y hxy; subst hab; subst hxy; rfl
      refine hcast_pair _ _ (by omega : S + (Nb + 4) + L.twoMul k = S + (Nb + L.twoMul k + 2) + 2) _ _ ?_
      rw [← L.comp_castRight]
      rw [L.comp_assoc (L.comp d (rhoWord wR Nb)), L.comp_assoc d]
      congr 1
      have hc1 : L.comp (L.c (cr := cr) (β := β) (A + Nb + 2) (A + 1) (by omega)) (rhoWord wR (Nb + 4)) =
          L.castRight (by omega : S + (Nb + 2) + L.twoMul k + 2 = S + (Nb + 4) + L.twoMul k)
            (L.comp (rhoWord wR (Nb + 2))
              (L.c (S + (Nb + 2) + L.twoMul k) (1 + S + k) (by omega))) := by
        rw [L.c_idx_congr (by omega : A + 1 = 1 + A) (by omega) (by omega)]
        have hc1_0 : L.comp (L.c (cr := cr) (β := β) (A + (Nb + 2)) (1 + A) (by omega))
            (rhoWord wR (Nb + 2 + 2)) =
            L.castRight (by omega : S + (Nb + 2) + L.twoMul k + 2 = S + (Nb + 2 + 2) + L.twoMul k)
              (L.comp (rhoWord wR (Nb + 2))
                (L.c (S + (Nb + 2) + L.twoMul k) (1 + S + k) (by omega))) := by
          simpa [S, k, L.castLeft_rfl] using hcom1
        exact hc1_0
      have hc2 : L.comp (L.c (cr := cr) (β := β) (A + Nb) (A + Nb + 1) (by omega)) (rhoWord wR (Nb + 2)) =
          L.castRight (by omega : S + Nb + L.twoMul k + 2 = S + (Nb + 2) + L.twoMul k)
            (L.comp (rhoWord wR Nb)
              (L.c (S + Nb + L.twoMul k) (Nb + 1 + S + k) (by omega))) := by
        rw [L.c_idx_congr (by omega : A + Nb + 1 = Nb + 1 + A) (by omega) (by omega)]
        have hc2_0 : L.comp (L.c (cr := cr) (β := β) (A + Nb) (Nb + 1 + A) (by omega))
            (rhoWord wR (Nb + 2)) =
            L.castRight (by omega : S + Nb + L.twoMul k + 2 = S + (Nb + 2) + L.twoMul k)
              (L.comp (rhoWord wR Nb)
                (L.c (S + Nb + L.twoMul k) (Nb + 1 + S + k) (by omega))) := by
          simpa [S, k, L.castLeft_rfl] using hcom2
        exact hc2_0
      rw [L.comp_assoc (L.c (A + Nb) _ _), hc1, L.comp_castRight, ← L.comp_assoc, hc2, L.comp_castMiddle]
      rw [L.castRight_castRight, L.comp_assoc (rhoWord wR Nb), ← L.comp_castRight]
      congr 1
      rw [L.castRight_comp]
      rw [← L.c_congr (by omega : S + Nb + L.twoMul k = S + (Nb + L.twoMul k)) (by omega)]
      rw [L.castLeft_castLeft, L.castLeft_rfl, L.comp_castMiddle]
      rw [L.c_idx_congr (by omega : Nb + 1 + S + k = Nb + k + 1 + S) (by omega) (by omega)]
      congr 1
      rw [← L.c_congr (by omega : S + (Nb + 2) + L.twoMul k = S + (Nb + L.twoMul k + 2)) (by omega)]
      rw [L.castRight_castLeft, L.castLeft_castLeft, L.c_idx_congr (by omega : 1 + S + k = k + 1 + S) (by omega) (by omega)]
    exact hsub (Nb + L.twoMul (rWord (w2 (.c A 0 (by omega)) (.cdag A 0 (by omega)))))
      (A + Nb + L.twoMul (rWord (w2 (.c A 0 (by omega)) (.cdag A 0 (by omega)))))
      (L.sumAcc 0 (Ns ++ [Nb + L.twoMul (rWord ((w2 (.c A 0 (by omega)) (.cdag A 0 (by omega))).append wR))]))
      (by rw [hr2]) (by rw [hr2]) (by rw [hNbL]) (by rw [hr2]) (by omega)
      (by rw [L.sumAcc_append, rWord_append]; simp only [S, L.sumAcc, hr2, k]; rw [L.twoMul_eq (rWord wR), L.twoMul_eq (2 + rWord wR)]; change L.sumAcc 0 Ns + (Nb + 4) + 2 * rWord wR = L.sumAcc 0 Ns + (Nb + 2 * (2 + rWord wR)); omega)
      (by rw [hNbL])
  rw [hdiagL]
  rw [mFold_snoc_c_cdag0Pow_last fs B hNs hNb (L.comp (L.comp d (L.castRight (by omega : S + Nb + L.twoMul k = S + (Nb + L.twoMul k)) (rhoWord wR Nb)))
      (L.c (cr := cr) (β := β) (S + (Nb + L.twoMul k)) ((Nb + k + 1) + S) (by omega))) vec uB]
  have hdiag2 : L.castRight (by rw [L.sumAcc_append]; simp [S, L.sumAcc]; omega :
        S + (Nb + L.twoMul k) + 2 = L.sumAcc 0 (Ns ++ [Nb + L.twoMul k + 2]))
      (L.comp (L.comp d (L.castRight (by omega : S + Nb + L.twoMul k = S + (Nb + L.twoMul k)) (rhoWord wR Nb)))
        (L.c (cr := cr) (β := β) (S + (Nb + L.twoMul k)) ((Nb + k + 1) + S) (by omega))) =
      L.comp (L.comp d (L.castRight (by omega : S + Nb + L.twoMul k = S + (Nb + L.twoMul k)) (rhoWord wR Nb)))
        (L.castRight (by rw [L.sumAcc_append]; simp [S, L.sumAcc]; omega :
            S + (Nb + L.twoMul k) + 2 = L.sumAcc 0 (Ns ++ [Nb + L.twoMul k + 2]))
          (L.c (cr := cr) (β := β) (S + (Nb + L.twoMul k)) ((Nb + k + 1) + S) (by omega))) := by
    rw [L.castRight_comp]
  rw [hdiag2]
  rw [mFold_snoc_rel_b fs B hNs (B.adm_add2 (adm_add_twoMul B hNb k)) (adm_add_twoMul B hNb k)
    (Nb + k + 1) (by omega) (by omega) (L.comp d (L.castRight (by omega : S + Nb + L.twoMul k = S + (Nb + L.twoMul k)) (rhoWord wR Nb))) vec _]
  rw [← B.act_comp, ← L.comp_assoc, L.c_cdag_eq (Nb + L.twoMul k) (Nb + k + 1) (by omega) (by omega)]
  rw [L.comp_smul_left, L.id_comp, B.act_smul_left]
  have hsm := QuotMod.sound (cr := cr) (MRel.lin_vec_smul (mFoldAdm_snoc hNs (adm_add_twoMul B hNb k)) β
    (L.castRight (by rw [L.sumAcc_append] :
      S + (Nb + L.twoMul k) = L.sumAcc 0 (Ns ++ [Nb + L.twoMul k]))
      (L.comp d (L.castRight (by omega : S + Nb + L.twoMul k = S + (Nb + L.twoMul k)) (rhoWord wR Nb))))
    (MVecSmul.snoc_last β vec (B.act (L.cdag0Pow Nb k) uB)))
  have hdiag_k : L.castRight (by rw [L.sumAcc_append] : S + (Nb + L.twoMul k) = L.sumAcc 0 (Ns ++ [Nb + L.twoMul k]))
      (L.comp d (L.castRight (by omega : S + Nb + L.twoMul k = S + (Nb + L.twoMul k)) (rhoWord wR Nb))) =
      L.comp d (L.castRight (by rw [L.sumAcc_append]; simp [L.sumAcc]; omega :
        L.sumAcc 0 Ns + Nb + L.twoMul (rWord wR) = L.sumAcc 0 (Ns ++ [Nb + L.twoMul (rWord wR)])) (rhoWord wR Nb)) := by
    rw [L.castRight_comp, L.castRight_castRight]
  have hsm_rhs : mFoldOf (fs ++ [B]) ⟨Ns ++ [Nb + L.twoMul k], mFoldAdm_snoc hNs (adm_add_twoMul B hNb k),
      L.castRight (by rw [L.sumAcc_append] : S + (Nb + L.twoMul k) = L.sumAcc 0 (Ns ++ [Nb + L.twoMul k]))
        (L.comp d (L.castRight (by omega : S + Nb + L.twoMul k = S + (Nb + L.twoMul k)) (rhoWord wR Nb))),
      vec.snoc (B.act (L.cdag0Pow Nb k) uB)⟩ =
      mFoldOf (fs ++ [B]) ⟨Ns ++ [Nb + L.twoMul (rWord wR)], mFoldAdm_snoc hNs (adm_add_twoMul B hNb (rWord wR)),
        L.comp d (L.castRight (by rw [L.sumAcc_append]; simp [L.sumAcc]; omega :
          L.sumAcc 0 Ns + Nb + L.twoMul (rWord wR) = L.sumAcc 0 (Ns ++ [Nb + L.twoMul (rWord wR)])) (rhoWord wR Nb)),
        vec.snoc (B.act (L.cdag0Pow Nb (rWord wR)) uB)⟩ := by
    rw [hdiag_k]
  exact hsm.trans (congrArg ((QuotMod.rmod (cr := cr) (α := MGen (fs ++ [B]) N) (rel := MRel (fs ++ [B]) N)).smul β) hsm_rhs)

private theorem snocPullExpr_rel_25i_1 (fs : List (Family cr β)) (B : Family cr β)
    {N A Nb : Nat} (hNb : B.adm Nb) {Ns : List Nat} (hNs : mFoldAdm fs Ns)
    (d : L cr β N (A + Nb)) (vec : MFamVec fs Ns) (uB : B.Obj Nb)
    (hn : 1 ≤ A) (wR : Word A (L.sumAcc 0 Ns)) :
    snocPullExpr fs B hNb hNs d vec uB (exprWrapWord (.nil A) wR (.of (w4 (.c A 1 (by omega)) (.cdag A 0 (by omega)) (.c A 0 (by omega)) (.cdag A 1 (by omega))))) =
    snocPullExpr fs B hNb hNs d vec uB (exprWrapWord (.nil A) wR (.of (.nil A))) := by
  dsimp only [snocPullExpr, exprWrapWord, QuotMod.evalExpr, Word.append]
  let k := rWord wR
  let S := L.sumAcc 0 Ns
  let wL := Word.append (w4 (.c A 1 (by omega)) (.cdag A 0 (by omega)) (.c A 0 (by omega)) (.cdag A 1 (by omega))) wR
  have htm := L.twoMul_eq k
  have htmL := L.twoMul_eq (rWord wL)
  have hrL : rWord wL = k + 2 := by
    dsimp only [wL]; rw [rWord_append]; simp [w4, rWord, rGen, k]; omega
  have hNbL : Nb + L.twoMul (rWord wL) = Nb + L.twoMul (k + 2) := by rw [hrL]
  dsimp only [snocPullWord]
  have hmL := mFoldOf_snoc_castNb fs B hNbL hNs
    (adm_add_twoMul B hNb (rWord wL))
    (adm_add_twoMul B hNb (k + 2))
    (L.comp d (L.castRight (by rw [L.sumAcc_append]; simp [L.sumAcc]; omega :
      L.sumAcc 0 Ns + Nb + L.twoMul (rWord wL) = L.sumAcc 0 (Ns ++ [Nb + L.twoMul (rWord wL)]))
      (rhoWord wL Nb)))
    vec (B.act (L.cdag0Pow Nb (rWord wL)) uB)
  rw [hmL]
  rw [cdag0Pow_cast_eq B hrL hNbL uB]
  have hdiagL : L.castRight (by rw [hNbL])
      (L.comp d (L.castRight (by rw [L.sumAcc_append]; simp [L.sumAcc]; omega :
        L.sumAcc 0 Ns + Nb + L.twoMul (rWord wL) = L.sumAcc 0 (Ns ++ [Nb + L.twoMul (rWord wL)]))
        (rhoWord wL Nb))) =
    L.comp (L.comp (L.comp d (L.c (cr := cr) (β := β) (A + Nb) A (by omega)))
        (L.castRight (by omega : S + (Nb + 2) + L.twoMul k = S + (Nb + L.twoMul k + 2)) (rhoWord wR (Nb + 2))))
      (L.castRight (by rw [L.sumAcc_append]; simp [L.sumAcc]; change S + (Nb + L.twoMul k + 2) + 2 = S + (Nb + (L.twoMul k + 2 + 2)); omega :
          S + (Nb + L.twoMul k + 2) + 2 = L.sumAcc 0 (Ns ++ [Nb + L.twoMul (k + 2)]))
        (L.c (cr := cr) (β := β) (S + (Nb + L.twoMul k + 2)) ((Nb + k + 3) + S) (by omega))) := by
    dsimp only [wL]
    rw [rhoWord_append, rhoWord_25i_1 A hn Nb, L.castRight_castRight]
    have hr2 : rWord (w4 (.c A 1 (by omega)) (.cdag A 0 (by omega)) (.c A 0 (by omega)) (.cdag A 1 (by omega))) = 2 := by
      simp [w4, rWord, rGen]
    have hcom1 := commutation_rho_c (cr := cr) (β := β) wR (Nb + 2) (Nb + 3) (by omega) (by omega)
    have hsub : ∀ (M1 M1' M2 : Nat) (hM1 : M1 = Nb + 4) (hM1' : M1' = A + Nb + 4)
        (hM2 : M2 = L.sumAcc 0 (Ns ++ [Nb + L.twoMul (k + 2)]))
        (h2 : A + Nb + 4 = M1') (h3 : A + M1 = M1')
        (h4 : S + M1 + L.twoMul k = M2) (h5 : M2 = L.sumAcc 0 (Ns ++ [Nb + L.twoMul (k + 2)])),
        L.castRight h5
          (L.comp d (L.castRight h4
            (L.comp (L.castRight h2 (L.comp (L.c (cr := cr) (β := β) (A + Nb) A (by omega)) (L.c (A + Nb + 2) (A + Nb + 3) (by omega))))
              (L.castLeft h3 (rhoWord wR M1))))) =
        L.comp (L.comp (L.comp d (L.c (cr := cr) (β := β) (A + Nb) A (by omega)))
            (L.castRight (by omega : S + (Nb + 2) + L.twoMul k = S + (Nb + L.twoMul k + 2)) (rhoWord wR (Nb + 2))))
          (L.castRight (by rw [L.sumAcc_append]; simp [L.sumAcc]; change S + (Nb + L.twoMul k + 2) + 2 = S + (Nb + (L.twoMul k + 2 + 2)); omega :
              S + (Nb + L.twoMul k + 2) + 2 = L.sumAcc 0 (Ns ++ [Nb + L.twoMul (k + 2)]))
            (L.c (cr := cr) (β := β) (S + (Nb + L.twoMul k + 2)) ((Nb + k + 3) + S) (by omega))) := by
      intro M1 M1' M2 hM1 hM1' hM2 h2 h3 h4 h5
      subst hM1; subst hM1'; subst hM2
      simp only [L.castRight_castRight, L.comp_castRight, L.comp_castMiddle, L.castLeft_rfl]
      have hcast_pair : ∀ {N0 B1 B2 C0 : Nat} (ha : B1 = C0) (hb : B2 = C0) (hab : B1 = B2)
          (x : L cr β N0 B1) (y : L cr β N0 B2), L.castRight hab x = y → L.castRight ha x = L.castRight hb y := by
        intro N0 B1 B2 C0 ha hb hab x y hxy; subst hab; subst hxy; rfl
      refine hcast_pair _ _ (by omega : S + (Nb + 4) + L.twoMul k = S + (Nb + L.twoMul k + 2) + 2) _ _ ?_
      have hrhs := L.comp_assoc (L.comp d (L.c (cr := cr) (β := β) (A + Nb) A (by omega))) (rhoWord wR (Nb + 2))
        (L.castLeft (by omega : S + (Nb + L.twoMul k + 2) = S + (Nb + 2) + L.twoMul k)
          (L.c (S + (Nb + L.twoMul k + 2)) (Nb + k + 3 + S) (by omega)))
      rw [← L.comp_castRight, L.comp_assoc (L.c (A + Nb) A _), ← L.comp_castRight, ← L.comp_assoc d, hrhs]
      congr 1
      have hc1 : L.comp (L.c (cr := cr) (β := β) (A + Nb + 2) (A + Nb + 3) (by omega)) (rhoWord wR (Nb + 4)) =
          L.castRight (by omega : S + (Nb + 2) + L.twoMul k + 2 = S + (Nb + 4) + L.twoMul k)
            (L.comp (rhoWord wR (Nb + 2))
              (L.c (S + (Nb + 2) + L.twoMul k) (Nb + 3 + S + k) (by omega))) := by
        rw [L.c_idx_congr (by omega : A + Nb + 3 = Nb + 3 + A) (by omega) (by omega)]
        have hc1_0 : L.comp (L.c (cr := cr) (β := β) (A + (Nb + 2)) (Nb + 3 + A) (by omega)) (rhoWord wR (Nb + 2 + 2)) =
            L.castRight (by omega : S + (Nb + 2) + L.twoMul k + 2 = S + (Nb + 2 + 2) + L.twoMul k)
              (L.comp (rhoWord wR (Nb + 2))
                (L.c (S + (Nb + 2) + L.twoMul k) (Nb + 3 + S + k) (by omega))) := by
          simpa [S, k, L.castLeft_rfl] using hcom1
        exact hc1_0
      rw [hc1, L.castRight_castRight, L.castRight_comp]
      congr 1
      rw [← L.c_congr (by omega : S + (Nb + 2) + L.twoMul k = S + (Nb + L.twoMul k + 2)) (by omega)]
      rw [L.castLeft_castLeft, L.castLeft_rfl, L.c_idx_congr (by omega : Nb + 3 + S + k = Nb + k + 3 + S) (by omega) (by omega)]
    exact hsub (Nb + L.twoMul (rWord (w4 (.c A 1 (by omega)) (.cdag A 0 (by omega)) (.c A 0 (by omega)) (.cdag A 1 (by omega)))))
      (A + Nb + L.twoMul (rWord (w4 (.c A 1 (by omega)) (.cdag A 0 (by omega)) (.c A 0 (by omega)) (.cdag A 1 (by omega)))))
      (L.sumAcc 0 (Ns ++ [Nb + L.twoMul (rWord ((w4 (.c A 1 (by omega)) (.cdag A 0 (by omega)) (.c A 0 (by omega)) (.cdag A 1 (by omega))).append wR))]))
      (by rw [hr2]) (by rw [hr2]) (by rw [hNbL]) (by rw [hr2]) (by omega)
      (by rw [L.sumAcc_append, rWord_append]; simp only [S, L.sumAcc, hr2, k]; rw [L.twoMul_eq (rWord wR), L.twoMul_eq (2 + rWord wR)]; change L.sumAcc 0 Ns + (Nb + 4) + 2 * rWord wR = L.sumAcc 0 Ns + (Nb + 2 * (2 + rWord wR)); omega)
      (by rw [hNbL])
  rw [hdiagL]
  rw [mFold_snoc_c_cdag0Pow_1 fs B hNs hNb (L.comp (L.comp d (L.c (A + Nb) A (by omega)))
      (L.castRight (by omega : S + (Nb + 2) + L.twoMul k = S + (Nb + L.twoMul k + 2)) (rhoWord wR (Nb + 2)))) vec uB]
  rw [B.act_comp]
  have hpull_d := (mFold_snoc_rel_d fs B hNs (adm_add_twoMul B hNb k) (B.adm_add2 (adm_add_twoMul B hNb k))
    (k + 1) (by omega) (by omega)
    (L.comp (L.comp d (L.c (A + Nb) A (by omega)))
      (L.castRight (by omega : S + (Nb + 2) + L.twoMul k = S + (Nb + L.twoMul k + 2)) (rhoWord wR (Nb + 2))))
    vec (B.act (L.cdag0Pow Nb k) uB)).symm
  rw [hpull_d]
  have hcom_d := commutation_rho_cdag (cr := cr) (β := β) wR Nb 1 (by omega) (by omega)
  have hdiag_fin : L.comp (L.comp (L.comp d (L.c (A + Nb) A (by omega)))
        (L.castRight (by omega : S + (Nb + 2) + L.twoMul k = S + (Nb + L.twoMul k + 2)) (rhoWord wR (Nb + 2))))
      (L.castLeft (by omega : S + (Nb + L.twoMul k) + 2 = S + (Nb + L.twoMul k + 2))
        (L.castRight (by rw [L.sumAcc_append])
          (L.cdag (S + (Nb + L.twoMul k)) (k + 1 + S) (by omega)))) =
      L.comp d (L.castRight (by rw [L.sumAcc_append]; simp [L.sumAcc]; omega :
        S + Nb + L.twoMul k = L.sumAcc 0 (Ns ++ [Nb + L.twoMul k])) (rhoWord wR Nb)) := by
    rw [L.comp_assoc (L.comp d _), L.comp_castMiddle]
    have hc_d : L.comp (rhoWord (cr := cr) (β := β) wR (Nb + 2))
        (L.castLeft (by omega : S + (Nb + L.twoMul k) + 2 = S + (Nb + 2) + L.twoMul k)
          (L.castRight (by rw [L.sumAcc_append])
            (L.cdag (S + (Nb + L.twoMul k)) (k + 1 + S) (by omega)))) =
        L.castRight (by rw [L.sumAcc_append]; simp [L.sumAcc]; omega :
          S + Nb + L.twoMul k = L.sumAcc 0 (Ns ++ [Nb + L.twoMul k]))
          (L.comp (L.cdag (cr := cr) (β := β) (A + Nb) (1 + A) (by omega)) (rhoWord wR Nb)) := by
      have hsub : ∀ (X K : Nat) (hX : X = S + Nb + L.twoMul k) (hK : K = S + Nb + L.twoMul k)
          (h1 : X + 2 = S + (Nb + 2) + L.twoMul k) (h2 : X = K) (h3 : S + Nb + L.twoMul k = K),
          L.comp (rhoWord (cr := cr) (β := β) wR (Nb + 2))
            (L.castLeft h1 (L.castRight h2 (L.cdag X (k + 1 + S) (by omega)))) =
          L.castRight h3 (L.comp (L.castLeft (by rfl : A + Nb + 2 = A + (Nb + 2))
            (L.cdag (cr := cr) (β := β) (A + Nb) (1 + A) (by omega))) (rhoWord wR Nb)) := by
        intro X K hX hK h1 h2 h3
        subst hX; subst hK
        rw [L.castRight_rfl, L.castRight_rfl, L.castLeft_rfl]
        rw [L.cdag_idx_congr (by omega : k + 1 + S = 1 + S + k) (by omega) (by omega)]
        have hc0 : L.comp (rhoWord (cr := cr) (β := β) wR (Nb + 2))
            (L.castLeft (by omega : S + Nb + L.twoMul k + 2 = S + (Nb + 2) + L.twoMul k)
              (L.cdag (S + Nb + L.twoMul k) (1 + S + k) (by omega))) =
            L.comp (L.cdag (cr := cr) (β := β) (A + Nb) (1 + A) (by omega)) (rhoWord wR Nb) := by
          simpa [S, k, L.castLeft_rfl, L.castRight_rfl] using hcom_d
        exact hc0
      exact hsub _ _ (by omega) (by rw [L.sumAcc_append]; simp [S, L.sumAcc]; omega) _ _ _
    rw [L.castLeft_castLeft, hc_d, L.comp_castRight, L.comp_assoc d, ← L.comp_assoc (L.c (A + Nb) A _)]
    rw [L.cdag_idx_congr (by omega : 1 + A = A + 1) (by omega) (by omega), L.c_cdag_adj1 (A + Nb) A hn (by omega), L.id_comp, ← L.comp_castRight]
  rw [hdiag_fin]

private theorem snocPullExpr_rel_25i_2 (fs : List (Family cr β)) (B : Family cr β)
    {N A Nb : Nat} (hNb : B.adm Nb) {Ns : List Nat} (hNs : mFoldAdm fs Ns)
    (d : L cr β N (A + Nb)) (vec : MFamVec fs Ns) (uB : B.Obj Nb)
    (hn : 1 ≤ A) (wR : Word A (L.sumAcc 0 Ns)) :
    snocPullExpr fs B hNb hNs d vec uB (exprWrapWord (.nil A) wR (.of (w4 (.c A 0 (by omega)) (.cdag A 1 (by omega)) (.c A 1 (by omega)) (.cdag A 0 (by omega))))) =
    snocPullExpr fs B hNb hNs d vec uB (exprWrapWord (.nil A) wR (.of (.nil A))) := by
  dsimp only [snocPullExpr, exprWrapWord, QuotMod.evalExpr, Word.append]
  let k := rWord wR
  let S := L.sumAcc 0 Ns
  let wL := Word.append (w4 (.c A 0 (by omega)) (.cdag A 1 (by omega)) (.c A 1 (by omega)) (.cdag A 0 (by omega))) wR
  have htm := L.twoMul_eq k
  have htmL := L.twoMul_eq (rWord wL)
  have hrL : rWord wL = k + 2 := by
    dsimp only [wL]; rw [rWord_append]; simp [w4, rWord, rGen, k]; omega
  have hNbL : Nb + L.twoMul (rWord wL) = Nb + L.twoMul (k + 2) := by rw [hrL]
  dsimp only [snocPullWord]
  have hmL := mFoldOf_snoc_castNb fs B hNbL hNs
    (adm_add_twoMul B hNb (rWord wL))
    (adm_add_twoMul B hNb (k + 2))
    (L.comp d (L.castRight (by rw [L.sumAcc_append]; simp [L.sumAcc]; omega :
      L.sumAcc 0 Ns + Nb + L.twoMul (rWord wL) = L.sumAcc 0 (Ns ++ [Nb + L.twoMul (rWord wL)]))
      (rhoWord wL Nb)))
    vec (B.act (L.cdag0Pow Nb (rWord wL)) uB)
  rw [hmL]
  rw [cdag0Pow_cast_eq B hrL hNbL uB]
  have hdiagL : L.castRight (by rw [hNbL])
      (L.comp d (L.castRight (by rw [L.sumAcc_append]; simp [L.sumAcc]; omega :
        L.sumAcc 0 Ns + Nb + L.twoMul (rWord wL) = L.sumAcc 0 (Ns ++ [Nb + L.twoMul (rWord wL)]))
        (rhoWord wL Nb))) =
    L.comp (L.comp (L.comp d (L.comp (L.omInv (A + Nb)) (L.c (cr := cr) (β := β) (A + Nb) 0 (by omega))))
        (L.castRight (by omega : S + (Nb + 2) + L.twoMul k = S + (Nb + L.twoMul k + 2)) (rhoWord wR (Nb + 2))))
      (L.castRight (by rw [L.sumAcc_append]; simp [L.sumAcc]; change S + (Nb + L.twoMul k + 2) + 2 = S + (Nb + (L.twoMul k + 2 + 2)); omega :
          S + (Nb + L.twoMul k + 2) + 2 = L.sumAcc 0 (Ns ++ [Nb + L.twoMul (k + 2)]))
        (L.c (cr := cr) (β := β) (S + (Nb + L.twoMul k + 2)) ((k + 1) + S) (by omega))) := by
    dsimp only [wL]
    rw [rhoWord_append, rhoWord_25i_2 A hn Nb, L.castRight_castRight]
    have hr2 : rWord (w4 (.c A 0 (by omega)) (.cdag A 1 (by omega)) (.c A 1 (by omega)) (.cdag A 0 (by omega))) = 2 := by
      simp [w4, rWord, rGen]
    have hcom1 := commutation_rho_c (cr := cr) (β := β) wR (Nb + 2) 1 (by omega) (by omega)
    have hsub : ∀ (M1 M1' M2 : Nat) (hM1 : M1 = Nb + 4) (hM1' : M1' = A + Nb + 4)
        (hM2 : M2 = L.sumAcc 0 (Ns ++ [Nb + L.twoMul (k + 2)]))
        (h2 : A + Nb + 4 = M1') (h3 : A + M1 = M1')
        (h4 : S + M1 + L.twoMul k = M2) (h5 : M2 = L.sumAcc 0 (Ns ++ [Nb + L.twoMul (k + 2)])),
        L.castRight h5
          (L.comp d (L.castRight h4
            (L.comp (L.castRight h2 (L.comp (L.omInv (A + Nb)) (L.comp (L.c (cr := cr) (β := β) (A + Nb) 0 (by omega)) (L.c (A + Nb + 2) (A + 1) (by omega)))))
              (L.castLeft h3 (rhoWord wR M1))))) =
        L.comp (L.comp (L.comp d (L.comp (L.omInv (A + Nb)) (L.c (cr := cr) (β := β) (A + Nb) 0 (by omega))))
            (L.castRight (by omega : S + (Nb + 2) + L.twoMul k = S + (Nb + L.twoMul k + 2)) (rhoWord wR (Nb + 2))))
          (L.castRight (by rw [L.sumAcc_append]; simp [L.sumAcc]; change S + (Nb + L.twoMul k + 2) + 2 = S + (Nb + (L.twoMul k + 2 + 2)); omega :
              S + (Nb + L.twoMul k + 2) + 2 = L.sumAcc 0 (Ns ++ [Nb + L.twoMul (k + 2)]))
            (L.c (cr := cr) (β := β) (S + (Nb + L.twoMul k + 2)) ((k + 1) + S) (by omega))) := by
      intro M1 M1' M2 hM1 hM1' hM2 h2 h3 h4 h5
      subst hM1; subst hM1'; subst hM2
      simp only [L.castRight_castRight, L.comp_castRight, L.comp_castMiddle, L.castLeft_rfl]
      have hcast_pair : ∀ {N0 B1 B2 C0 : Nat} (ha : B1 = C0) (hb : B2 = C0) (hab : B1 = B2)
          (x : L cr β N0 B1) (y : L cr β N0 B2), L.castRight hab x = y → L.castRight ha x = L.castRight hb y := by
        intro N0 B1 B2 C0 ha hb hab x y hxy; subst hab; subst hxy; rfl
      refine hcast_pair _ _ (by omega : S + (Nb + 4) + L.twoMul k = S + (Nb + L.twoMul k + 2) + 2) _ _ ?_
      have hrhs := L.comp_assoc (L.comp d (L.comp (L.omInv (A + Nb)) (L.c (cr := cr) (β := β) (A + Nb) 0 (by omega))))
        (rhoWord wR (Nb + 2))
        (L.castLeft (by omega : S + (Nb + L.twoMul k + 2) = S + (Nb + 2) + L.twoMul k)
          (L.c (S + (Nb + L.twoMul k + 2)) (k + 1 + S) (by omega)))
      rw [← L.comp_castRight, L.comp_assoc (L.omInv (A + Nb)), L.comp_assoc (L.c (A + Nb) 0 _), ← L.comp_castRight]
      rw [← L.comp_castRight, ← L.comp_assoc (L.omInv (A + Nb)), ← L.comp_assoc d, hrhs]
      congr 1
      have hc1 : L.comp (L.c (cr := cr) (β := β) (A + Nb + 2) (A + 1) (by omega)) (rhoWord wR (Nb + 4)) =
          L.castRight (by omega : S + (Nb + 2) + L.twoMul k + 2 = S + (Nb + 4) + L.twoMul k)
            (L.comp (rhoWord wR (Nb + 2))
              (L.c (S + (Nb + 2) + L.twoMul k) (1 + S + k) (by omega))) := by
        rw [L.c_idx_congr (by omega : A + 1 = 1 + A) (by omega) (by omega)]
        have hc1_0 : L.comp (L.c (cr := cr) (β := β) (A + (Nb + 2)) (1 + A) (by omega)) (rhoWord wR (Nb + 2 + 2)) =
            L.castRight (by omega : S + (Nb + 2) + L.twoMul k + 2 = S + (Nb + 2 + 2) + L.twoMul k)
              (L.comp (rhoWord wR (Nb + 2))
                (L.c (S + (Nb + 2) + L.twoMul k) (1 + S + k) (by omega))) := by
          simpa [S, k, L.castLeft_rfl] using hcom1
        exact hc1_0
      rw [hc1, L.castRight_castRight, L.castRight_comp]
      congr 1
      rw [← L.c_congr (by omega : S + (Nb + 2) + L.twoMul k = S + (Nb + L.twoMul k + 2)) (by omega)]
      rw [L.castLeft_castLeft, L.castLeft_rfl, L.c_idx_congr (by omega : 1 + S + k = k + 1 + S) (by omega) (by omega)]
    exact hsub (Nb + L.twoMul (rWord (w4 (.c A 0 (by omega)) (.cdag A 1 (by omega)) (.c A 1 (by omega)) (.cdag A 0 (by omega)))))
      (A + Nb + L.twoMul (rWord (w4 (.c A 0 (by omega)) (.cdag A 1 (by omega)) (.c A 1 (by omega)) (.cdag A 0 (by omega)))))
      (L.sumAcc 0 (Ns ++ [Nb + L.twoMul (rWord ((w4 (.c A 0 (by omega)) (.cdag A 1 (by omega)) (.c A 1 (by omega)) (.cdag A 0 (by omega))).append wR))]))
      (by rw [hr2]) (by rw [hr2]) (by rw [hNbL]) (by rw [hr2]) (by omega)
      (by rw [L.sumAcc_append, rWord_append]; simp only [S, L.sumAcc, hr2, k]; rw [L.twoMul_eq (rWord wR), L.twoMul_eq (2 + rWord wR)]; change L.sumAcc 0 Ns + (Nb + 4) + 2 * rWord wR = L.sumAcc 0 Ns + (Nb + 2 * (2 + rWord wR)); omega)
      (by rw [hNbL])
  rw [hdiagL]
  rw [mFold_snoc_c_cdag0Pow_last fs B hNs hNb (L.comp (L.comp d (L.comp (L.omInv (A + Nb)) (L.c (cr := cr) (β := β) (A + Nb) 0 (by omega))))
      (L.castRight (by omega : S + (Nb + 2) + L.twoMul k = S + (Nb + L.twoMul k + 2)) (rhoWord wR (Nb + 2)))) vec uB]
  rw [B.act_comp]
  have hpull_d := (mFold_snoc_rel_d fs B hNs (adm_add_twoMul B hNb k) (B.adm_add2 (adm_add_twoMul B hNb k))
    (Nb + k + 1) (by omega) (by omega)
    (L.comp (L.comp d (L.comp (L.omInv (A + Nb)) (L.c (cr := cr) (β := β) (A + Nb) 0 (by omega))))
      (L.castRight (by omega : S + (Nb + 2) + L.twoMul k = S + (Nb + L.twoMul k + 2)) (rhoWord wR (Nb + 2))))
    vec (B.act (L.cdag0Pow Nb k) uB)).symm
  rw [hpull_d]
  have hcom_d := commutation_rho_cdag (cr := cr) (β := β) wR Nb (Nb + 1) (by omega) (by omega)
  have hdiag_fin : L.comp (L.comp (L.comp d (L.comp (L.omInv (A + Nb)) (L.c (cr := cr) (β := β) (A + Nb) 0 (by omega))))
        (L.castRight (by omega : S + (Nb + 2) + L.twoMul k = S + (Nb + L.twoMul k + 2)) (rhoWord wR (Nb + 2))))
      (L.castLeft (by omega : S + (Nb + L.twoMul k) + 2 = S + (Nb + L.twoMul k + 2))
        (L.castRight (by rw [L.sumAcc_append])
          (L.cdag (S + (Nb + L.twoMul k)) (Nb + k + 1 + S) (by omega)))) =
      L.comp d (L.castRight (by rw [L.sumAcc_append]; simp [L.sumAcc]; omega :
        S + Nb + L.twoMul k = L.sumAcc 0 (Ns ++ [Nb + L.twoMul k])) (rhoWord wR Nb)) := by
    rw [L.comp_assoc (L.comp d _), L.comp_castMiddle]
    have hc_d : L.comp (rhoWord (cr := cr) (β := β) wR (Nb + 2))
        (L.castLeft (by omega : S + (Nb + L.twoMul k) + 2 = S + (Nb + 2) + L.twoMul k)
          (L.castRight (by rw [L.sumAcc_append])
            (L.cdag (S + (Nb + L.twoMul k)) (Nb + k + 1 + S) (by omega)))) =
        L.castRight (by rw [L.sumAcc_append]; simp [L.sumAcc]; omega :
          S + Nb + L.twoMul k = L.sumAcc 0 (Ns ++ [Nb + L.twoMul k]))
          (L.comp (L.cdag (cr := cr) (β := β) (A + Nb) (A + Nb + 1) (by omega)) (rhoWord wR Nb)) := by
      have hsub : ∀ (X K : Nat) (hX : X = S + Nb + L.twoMul k) (hK : K = S + Nb + L.twoMul k)
          (h1 : X + 2 = S + (Nb + 2) + L.twoMul k) (h2 : X = K) (h3 : S + Nb + L.twoMul k = K),
          L.comp (rhoWord (cr := cr) (β := β) wR (Nb + 2))
            (L.castLeft h1 (L.castRight h2 (L.cdag X (Nb + k + 1 + S) (by omega)))) =
          L.castRight h3 (L.comp (L.castLeft (by rfl : A + Nb + 2 = A + (Nb + 2))
            (L.cdag (cr := cr) (β := β) (A + Nb) (A + Nb + 1) (by omega))) (rhoWord wR Nb)) := by
        intro X K hX hK h1 h2 h3
        subst hX; subst hK
        rw [L.castRight_rfl, L.castRight_rfl, L.castLeft_rfl]
        rw [L.cdag_idx_congr (by omega : Nb + k + 1 + S = Nb + 1 + S + k) (by omega) (by omega)]
        rw [L.cdag_idx_congr (by omega : A + Nb + 1 = Nb + 1 + A) (by omega) (by omega)]
        have hc0 : L.comp (rhoWord (cr := cr) (β := β) wR (Nb + 2))
            (L.castLeft (by omega : S + Nb + L.twoMul k + 2 = S + (Nb + 2) + L.twoMul k)
              (L.cdag (S + Nb + L.twoMul k) (Nb + 1 + S + k) (by omega))) =
            L.comp (L.cdag (cr := cr) (β := β) (A + Nb) (Nb + 1 + A) (by omega)) (rhoWord wR Nb) := by
          simpa [S, k, L.castLeft_rfl, L.castRight_rfl] using hcom_d
        exact hc0
      exact hsub _ _ (by omega) (by rw [L.sumAcc_append]; simp [S, L.sumAcc]; omega) _ _ _
    rw [L.castLeft_castLeft]
    rw [hc_d, L.comp_castRight, L.comp_assoc d, L.comp_assoc (L.omInv (A + Nb)), ← L.comp_assoc (L.c (A + Nb) 0 _)]
    rw [← L.om_eq_c0_cdag_last (A + Nb), ← L.comp_assoc (L.omInv (A + Nb)), L.omInv_om (A + Nb) (by omega), L.id_comp, ← L.comp_castRight]
  rw [hdiag_fin]

private theorem snocPullExpr_respects_BaseLRel_right (fs : List (Family cr β)) (B : Family cr β)
    {N A C Nb : Nat} (hNb : B.adm Nb) {Ns : List Nat} (hNs : mFoldAdm fs Ns)
    (d : L cr β N (A + Nb)) (vec : MFamVec fs Ns) (uB : B.Obj Nb)
    {e₁ e₂ : ModExpr R (Word A C)} (hb : BaseLRel cr β e₁ e₂)
    (wR : Word C (L.sumAcc 0 Ns)) :
    snocPullExpr fs B hNb hNs d vec uB (exprWrapWord (.nil A) wR e₁) =
    snocPullExpr fs B hNb hNs d vec uB (exprWrapWord (.nil A) wR e₂) := by
  have h18 : ∀ {w₁ w₂ : Word A C}, BaseLRel cr β (.of w₁) (.of w₂) → rWord w₁ = rWord w₂ →
      snocPullWord fs B hNb hNs d vec uB (Word.append (.nil A) (Word.append w₁ wR)) =
      snocPullWord fs B hNb hNs d vec uB (Word.append (.nil A) (Word.append w₂ wR)) := by
    intro w₁ w₂ hb' hr
    exact snocPullWord_congr_word fs B hNb hNs d vec uB hr (rhoWord_BaseLRel_of hb' hr Nb) wR
  cases hb with
  | rel_25d_eq _ j hj1 hj =>
    dsimp only [snocPullExpr, exprWrapWord, QuotMod.evalExpr, Word.append]
    rw [snocPullWord_append]
    have hr0 : rWord (w2 (.c A j (by omega)) (.cdag A j (by omega))) = 0 := by
      dsimp [w2, rWord]; rw [rGen_c_pos hj1, rGen_cdag_pos hj1]
    have hrho := rhoWord_25d_eq (cr := cr) (β := β) A j hj1 hj Nb
    have hsub : ∀ (r₁ : Nat) (hr' : r₁ = 0)
        (hNb1 : B.adm (Nb + L.twoMul r₁))
        (rw1 : L cr β (A + Nb) (A + (Nb + L.twoMul r₁)))
        (hrw : rw1 = L.castRight (by rw [hr']; rfl) ((L.rmod (A + Nb) (A + Nb)).smul β (L.id (A + Nb))))
        (cd1 : L cr β (Nb + L.twoMul r₁) Nb)
        (hcd : cd1 = L.castLeft (by rw [hr']; rfl) (L.id Nb)),
        snocPullWord fs B hNb1 hNs (L.comp d rw1) vec (B.act cd1 uB) wR =
        (QuotMod.rmod (cr := cr) (α := MGen (fs ++ [B]) N) (rel := MRel (fs ++ [B]) N)).smul β
          (snocPullWord fs B hNb hNs d vec uB wR) := by
      intro r₁ hr' hNb1 rw1 hrw cd1 hcd
      subst hr'; subst hrw; subst hcd
      rw [L.castRight_rfl, L.castLeft_rfl, L.comp_smul_right, L.comp_id]
      have hactid : B.act (L.id Nb) uB = uB := B.act_id uB
      have hsub2 : ∀ (M : Nat) (hM : M = Nb) (hadm : B.adm M) (v : B.Obj M) (hv : v = hM ▸ uB),
          snocPullWord fs B hadm hNs ((L.rmod N (A + M)).smul β (hM ▸ d)) vec v wR =
          (QuotMod.rmod (cr := cr) (α := MGen (fs ++ [B]) N) (rel := MRel (fs ++ [B]) N)).smul β
            (snocPullWord fs B hNb hNs d vec uB wR) := by
        intro M hM hadm v hv; subst hM; rw [hv]
        exact snocPullWord_smul fs B hadm hNs β d vec uB wR
      exact hsub2 (Nb + L.twoMul 0) rfl hNb1 (B.act (L.id Nb) uB) hactid
    refine hsub (rWord (w2 (.c A j (by omega)) (.cdag A j (by omega)))) hr0 _ _ ?_ _ ?_
    · rw [hrho, L.castRight_castRight]
    · have hcd_eq : ∀ (a : Nat) (ha : a = 0),
          L.cdag0Pow (cr := cr) (β := β) Nb a = L.castLeft (by rw [ha]; rfl) (L.id Nb) := by
        intro a ha; subst ha; rfl
      exact hcd_eq _ hr0
  | rel_25h_0 _ => exact snocPullExpr_rel_25h_0 fs B hNb hNs d vec uB wR
  | rel_25i_1 _ hn => exact snocPullExpr_rel_25i_1 fs B hNb hNs d vec uB hn wR
  | rel_25i_2 _ hn => exact snocPullExpr_rel_25i_2 fs B hNb hNs d vec uB hn wR
  | rel_25a_le _ j k hj1 hjk hk =>
    exact h18 (BaseLRel.rel_25a_le A j k hj1 hjk hk)
      (by simp only [w2, rWord, rGen_c_pos hj1, rGen_c_pos (by omega : 1 ≤ k), rGen_c_pos (by omega : 1 ≤ k - 2)])
  | rel_25a_ge _ j k hk1 hkj hj =>
    exact h18 (BaseLRel.rel_25a_ge A j k hk1 hkj hj)
      (by simp only [w2, rWord, rGen_c_pos (by omega : 1 ≤ j), rGen_c_pos hk1])
  | rel_25b_le _ j k hj1 hjk hk =>
    exact h18 (BaseLRel.rel_25b_le C j k hj1 hjk hk)
      (by simp only [w2, rWord, rGen_cdag_pos hj1, rGen_cdag_pos (by omega : 1 ≤ k)])
  | rel_25b_ge _ j k hk1 hkj hj =>
    exact h18 (BaseLRel.rel_25b_ge C j k hk1 hkj hj)
      (by simp only [w2, rWord, rGen_cdag_pos (by omega : 1 ≤ j), rGen_cdag_pos hk1, rGen_cdag_pos (by omega : 1 ≤ j - 2)])
  | rel_25c_lt n j k hj1 hjk hk =>
    exact h18 (BaseLRel.rel_25c_lt n j k hj1 hjk hk)
      (by simp only [w2, rWord, rGen_cdag_pos hj1, rGen_c_pos (by omega : 1 ≤ k)])
  | rel_25c_eq1 n j hj1 hj =>
    exact h18 (BaseLRel.rel_25c_eq1 n j hj1 hj)
      (by simp only [w2, rWord, rGen_cdag_pos hj1, rGen_c_pos hj1])
  | rel_25c_eq2 n j hj1 hj =>
    exact h18 (BaseLRel.rel_25c_eq2 n j hj1 hj)
      (by simp only [w2, rWord, rGen_cdag_pos hj1, rGen_c_pos hj1])
  | rel_25c_gt n j k hk1 hkj hj =>
    exact h18 (BaseLRel.rel_25c_gt n j k hk1 hkj hj)
      (by simp only [w2, rWord, rGen_cdag_pos (by omega : 1 ≤ j), rGen_c_pos hk1])
  | rel_25d_le n j k hj1 hjk hk =>
    exact h18 (BaseLRel.rel_25d_le n j k hj1 hjk hk)
      (by simp only [w2, rWord, rGen_c_pos hj1, rGen_cdag_pos (by omega : 1 ≤ k), rGen_cdag_pos (by omega : 1 ≤ k - 2)])
  | rel_25d_adj1 _ j hj1 hj =>
    exact h18 (BaseLRel.rel_25d_adj1 A j hj1 hj)
      (by simp only [w2, rWord, rGen_c_pos hj1]; rfl)
  | rel_25d_adj2 _ j hj1 hj =>
    exact h18 (BaseLRel.rel_25d_adj2 A j hj1 hj)
      (by simp only [w2, rWord, rGen_cdag_pos hj1])
  | rel_25d_ge n j k hk1 hkj hj =>
    exact h18 (BaseLRel.rel_25d_ge n j k hk1 hkj hj)
      (by simp only [w2, rWord, rGen_c_pos (by omega : 1 ≤ j), rGen_cdag_pos hk1, rGen_c_pos (by omega : 1 ≤ j - 2)])
  | rel_25e _ j hj2 hj =>
    exact h18 (BaseLRel.rel_25e A j hj2 hj)
      (by simp only [w2, rWord, rGen_c_pos (by omega : 1 ≤ j), rGen_c_pos (by omega : 1 ≤ j - 1)]; rfl)
  | rel_25f _ j hj1 hj =>
    exact h18 (BaseLRel.rel_25f C j hj1 hj)
      (by simp only [w2, rWord, rGen_cdag_pos hj1]; rfl)
  | rel_25g n j hj1 hj =>
    exact h18 (BaseLRel.rel_25g n j hj1 hj)
      (by simp only [w2, rWord, rGen_c_pos hj1]; rfl)
  | rel_25h_1 _ =>
    exact h18 (BaseLRel.rel_25h_1 A)
      (by simp only [w2, rWord]; rfl)
  | rel_25h_mid n j hj2 hj =>
    exact h18 (BaseLRel.rel_25h_mid n j hj2 hj)
      (by simp only [w2, rWord, rGen_cdag_pos (by omega : 1 ≤ j), rGen_cdag_pos (by omega : 1 ≤ j - 1)]; rfl)
  | rel_25h_last _ =>
    exact h18 (BaseLRel.rel_25h_last A)
      (by simp only [w2, rWord]; rfl)

def snocPullDiag (fs : List (Family cr β)) (B : Family cr β)
    {N N'A Nb : Nat} (hNb : B.adm Nb) {Ns : List Nat} (hNs : mFoldAdm fs Ns)
    (d : L cr β N (N'A + Nb)) (vec : MFamVec fs Ns) (uB : B.Obj Nb) :
    RLinMap (L.rmod (cr := cr) (β := β) N'A (L.sumAcc 0 Ns))
            (QuotMod.rmod (cr := cr) (α := MGen (fs ++ [B]) N) (rel := MRel (fs ++ [B]) N)) :=
  QuotMod.lift QuotMod.rmod (snocPullWord fs B hNb hNs d vec uB) (by
    intro x y hrel
    cases hrel with
    | @ctx A C w₁ w₂ x' y' hb =>
      change snocPullExpr fs B hNb hNs d vec uB (exprWrapWord w₁ w₂ x') =
             snocPullExpr fs B hNb hNs d vec uB (exprWrapWord w₁ w₂ y')
      have hL := snocPullExpr_wrapSplit fs B hNb hNs d vec uB w₁ w₂ x'
      have hR := snocPullExpr_wrapSplit fs B hNb hNs d vec uB w₁ w₂ y'
      rw [hL, hR]
      rw [snocPullExpr_wrapLeft, snocPullExpr_wrapLeft]
      exact snocPullExpr_respects_BaseLRel_right fs B (adm_add_twoMul B hNb (rWord w₁)) hNs
        (L.comp d (L.castRight (by have := L.twoMul_eq (rWord w₁); omega :
          A + Nb + L.twoMul (rWord w₁) = A + (Nb + L.twoMul (rWord w₁))) (rhoWord w₁ Nb)))
        vec (B.act (L.cdag0Pow Nb (rWord w₁)) uB) hb w₂)

theorem snocPullDiag_ofWord (fs : List (Family cr β)) (B : Family cr β)
    {N N'A Nb : Nat} (hNb : B.adm Nb) {Ns : List Nat} (hNs : mFoldAdm fs Ns)
    (d : L cr β N (N'A + Nb)) (vec : MFamVec fs Ns) (uB : B.Obj Nb)
    (w : Word N'A (L.sumAcc 0 Ns)) :
    (snocPullDiag fs B hNb hNs d vec uB).toFun (L.ofWord w) =
    snocPullWord fs B hNb hNs d vec uB w := rfl

theorem snocPullDiag_id (fs : List (Family cr β)) (B : Family cr β)
    {N Nb : Nat} (hNb : B.adm Nb) {Ns : List Nat} (hNs : mFoldAdm fs Ns)
    (d : L cr β N (L.sumAcc 0 Ns + Nb)) (vec : MFamVec fs Ns) (uB : B.Obj Nb) :
    (snocPullDiag fs B hNb hNs d vec uB).toFun (L.id (L.sumAcc 0 Ns)) =
    mFoldOf (fs ++ [B]) ⟨Ns ++ [Nb], mFoldAdm_snoc hNs hNb,
      L.castRight (by rw [L.sumAcc_append]) d, vec.snoc uB⟩ := by
  change snocPullWord fs B hNb hNs d vec uB (.nil (L.sumAcc 0 Ns)) = _
  dsimp only [snocPullWord]
  have hsub : ∀ (K : Nat) (hK : K = 0)
      (id_t : L cr β (L.sumAcc 0 Ns + Nb) (L.sumAcc 0 Ns + Nb + L.twoMul K))
      (hid : id_t = L.castRight (by rw [hK]; dsimp [L.twoMul]) (L.id (L.sumAcc 0 Ns + Nb)))
      (h1 : L.sumAcc 0 Ns + Nb + L.twoMul K = L.sumAcc 0 (Ns ++ [Nb + L.twoMul K]))
      (h2 : L.sumAcc 0 Ns + Nb = L.sumAcc 0 (Ns ++ [Nb])),
      mFoldOf (fs ++ [B]) ⟨Ns ++ [Nb + L.twoMul K], mFoldAdm_snoc hNs (adm_add_twoMul B hNb K),
        L.comp d (L.castRight h1 id_t),
        vec.snoc (B.act (L.cdag0Pow Nb K) uB)⟩ =
      mFoldOf (fs ++ [B]) ⟨Ns ++ [Nb], mFoldAdm_snoc hNs hNb, L.castRight h2 d, vec.snoc uB⟩ := by
    intro K hK id_t hid h1 h2; subst hK; subst hid
    change mFoldOf (fs ++ [B]) ⟨Ns ++ [Nb], mFoldAdm_snoc hNs hNb,
      L.comp d (L.castRight h1 (L.id (L.sumAcc 0 Ns + Nb))),
      vec.snoc (B.act (L.id Nb) uB)⟩ = _
    rw [B.act_id, L.comp_castRight, L.comp_id]
  exact hsub (rWord (.nil (L.sumAcc 0 Ns))) rfl _ rfl _ _

theorem snocPullDiag_comp_left (fs : List (Family cr β)) (B : Family cr β)
    {M N N'A Nb : Nat} (hNb : B.adm Nb) {Ns : List Nat} (hNs : mFoldAdm fs Ns)
    (d_left : L cr β M N) (d1 : L cr β N (N'A + Nb)) (vec : MFamVec fs Ns) (uB : B.Obj Nb)
    (dA : L cr β N'A (L.sumAcc 0 Ns)) :
    (snocPullDiag fs B hNb hNs (L.comp d_left d1) vec uB).toFun dA =
    (mFoldFusion (fs ++ [B])).act d_left ((snocPullDiag fs B hNb hNs d1 vec uB).toFun dA) :=
  QuotMod.ext_of _
    (φ := snocPullDiag fs B hNb hNs (L.comp d_left d1) vec uB)
    (ψ := RLinMap.comp ((mFoldFusion (fs ++ [B])).actLin d_left) (snocPullDiag fs B hNb hNs d1 vec uB))
    (fun w => by
      change snocPullWord fs B hNb hNs (L.comp d_left d1) vec uB w =
        (mFoldFusion (fs ++ [B])).act d_left (snocPullWord fs B hNb hNs d1 vec uB w)
      dsimp only [snocPullWord, mFoldOf]
      change mFoldOf (fs ++ [B]) ⟨_, _, L.comp (L.comp d_left d1) _, _⟩ =
        mFoldOf (fs ++ [B]) ⟨_, _, L.comp d_left (L.comp d1 _), _⟩
      rw [L.comp_assoc]) dA

theorem snocPullDiag_add_vec (fs : List (Family cr β)) (B : Family cr β)
    {N N'A Nb : Nat} (hNb : B.adm Nb) {Ns : List Nat} (hNs : mFoldAdm fs Ns)
    (d : L cr β N (N'A + Nb)) {v₁ v₂ v₃ : MFamVec fs Ns} (hadd : MVecAdd v₁ v₂ v₃)
    (uB : B.Obj Nb) (dA : L cr β N'A (L.sumAcc 0 Ns)) :
    (snocPullDiag fs B hNb hNs d v₃ uB).toFun dA =
    QuotMod.rmod.add ((snocPullDiag fs B hNb hNs d v₁ uB).toFun dA)
      ((snocPullDiag fs B hNb hNs d v₂ uB).toFun dA) :=
  QuotMod.ext_of _
    (φ := snocPullDiag fs B hNb hNs d v₃ uB)
    (ψ := {
      toFun := fun x => QuotMod.rmod.add ((snocPullDiag fs B hNb hNs d v₁ uB).toFun x)
        ((snocPullDiag fs B hNb hNs d v₂ uB).toFun x)
      map_add := fun x y => by
        rw [(snocPullDiag fs B hNb hNs d v₁ uB).map_add,
            (snocPullDiag fs B hNb hNs d v₂ uB).map_add]
        rw [QuotMod.rmod.add_assoc, ← QuotMod.rmod.add_assoc ((snocPullDiag fs B hNb hNs d v₁ uB).toFun y),
            QuotMod.rmod.add_comm ((snocPullDiag fs B hNb hNs d v₁ uB).toFun y),
            QuotMod.rmod.add_assoc, ← QuotMod.rmod.add_assoc]
      map_smul := fun r x => by
        rw [(snocPullDiag fs B hNb hNs d v₁ uB).map_smul,
            (snocPullDiag fs B hNb hNs d v₂ uB).map_smul, QuotMod.rmod.smul_add] })
    (fun w => by
      change snocPullWord fs B hNb hNs d v₃ uB w =
        QuotMod.rmod.add (snocPullWord fs B hNb hNs d v₁ uB w) (snocPullWord fs B hNb hNs d v₂ uB w)
      dsimp only [snocPullWord, mFoldOf]
      exact QuotMod.sound (MRel.lin_vec_add _ _ (MVecAdd.of_left hadd _))) dA

theorem snocPullDiag_smul_vec (fs : List (Family cr β)) (B : Family cr β)
    {N N'A Nb : Nat} (hNb : B.adm Nb) {Ns : List Nat} (hNs : mFoldAdm fs Ns)
    (r : R) (d : L cr β N (N'A + Nb)) {v₁ v₂ : MFamVec fs Ns} (hsmul : MVecSmul r v₁ v₂)
    (uB : B.Obj Nb) (dA : L cr β N'A (L.sumAcc 0 Ns)) :
    (snocPullDiag fs B hNb hNs d v₂ uB).toFun dA =
    QuotMod.rmod.smul r ((snocPullDiag fs B hNb hNs d v₁ uB).toFun dA) :=
  QuotMod.ext_of _
    (φ := snocPullDiag fs B hNb hNs d v₂ uB)
    (ψ := {
      toFun := fun x => QuotMod.rmod.smul r ((snocPullDiag fs B hNb hNs d v₁ uB).toFun x)
      map_add := fun x y => by
        rw [(snocPullDiag fs B hNb hNs d v₁ uB).map_add, QuotMod.rmod.smul_add]
      map_smul := fun s x => by
        rw [(snocPullDiag fs B hNb hNs d v₁ uB).map_smul, ← QuotMod.rmod.mul_smul,
            cr.mul_comm, QuotMod.rmod.mul_smul] })
    (fun w => by
      change snocPullWord fs B hNb hNs d v₂ uB w =
        QuotMod.rmod.smul r (snocPullWord fs B hNb hNs d v₁ uB w)
      dsimp only [snocPullWord, mFoldOf]
      exact QuotMod.sound (MRel.lin_vec_smul _ r _ (MVecSmul.of_left hsmul _))) dA

private theorem snocPullDiag_castRight_word (fs : List (Family cr β)) (B : Family cr β)
    {N N'A Nb M : Nat} (hNb : B.adm Nb) {Ns : List Nat} (hNs : mFoldAdm fs Ns)
    (hM : M = L.sumAcc 0 Ns) (d : L cr β N (N'A + Nb)) (vec : MFamVec fs Ns) (uB : B.Obj Nb)
    (w : Word N'A M) :
    (snocPullDiag fs B hNb hNs d vec uB).toFun (L.castRight hM (L.ofWord w)) =
    mFoldOf (fs ++ [B]) ⟨Ns ++ [Nb + L.twoMul (rWord w)], mFoldAdm_snoc hNs (adm_add_twoMul B hNb (rWord w)),
      L.comp d (L.castRight (by rw [L.sumAcc_append]; simp [L.sumAcc]; omega :
        M + Nb + L.twoMul (rWord w) = L.sumAcc 0 (Ns ++ [Nb + L.twoMul (rWord w)])) (rhoWord w Nb)),
      vec.snoc (B.act (L.cdag0Pow Nb (rWord w)) uB)⟩ := by
  subst hM; rfl

private theorem rhoWord_single_c_pos {n j Ntail : Nat} (hj1 : 1 ≤ j) (hj : j < n + 2) :
    rhoWord (cr := cr) (β := β) (.cons (.c n j hj) (.nil (n + 2))) Ntail =
    L.castRight (by dsimp [rWord]; rw [rGen_c_pos hj1 hj]; dsimp [L.twoMul]; omega :
        n + Ntail + 2 = n + 2 + Ntail + L.twoMul (rWord (.cons (.c n j hj) (.nil (n + 2)))))
      (L.c (n + Ntail) j (by omega)) := by
  dsimp [rhoWord]
  rw [rhoGen_c_pos hj1 hj]
  have hr0 : rGen (.c n j hj) = 0 := rGen_c_pos hj1 hj
  have hsub : ∀ (r0 r_all : Nat) (hr0' : r0 = 0) (hr_all : r_all = r0)
      (h1 : n + 2 + (Ntail + L.twoMul r0) = n + 2 + Ntail + L.twoMul r0)
      (h2 : n + 2 + (Ntail + L.twoMul r0) = n + 2 + Ntail + L.twoMul r0)
      (h3 : n + Ntail + 2 = n + 2 + Ntail + L.twoMul r0)
      (h4 : n + 2 + Ntail + L.twoMul r0 = n + 2 + Ntail + L.twoMul r_all)
      (h5 : n + Ntail + 2 = n + 2 + Ntail + L.twoMul r_all),
      L.castRight h4 (L.comp (L.castRight h3 (L.c (cr := cr) (β := β) (n + Ntail) j (by omega)))
        (L.castLeft h1 (L.castRight h2 (L.id (n + 2 + (Ntail + L.twoMul r0)))))) =
      L.castRight h5 (L.c (n + Ntail) j (by omega)) := by
    intro r0 r_all hr0' hr_all h1 h2 h3 h4 h5; subst hr_all; subst hr0'
    dsimp [L.twoMul]
    have hsub2 : ∀ (M1 M2 : Nat) (hM1 : M1 = n + Ntail + 2) (hM2 : M2 = n + Ntail + 2)
        (h1' : M1 = M2) (h2' : M1 = M2) (h3' : n + Ntail + 2 = M2)
        (h4' : M2 = M2) (h5' : n + Ntail + 2 = M2),
        L.castRight h4' (L.comp (L.castRight h3' (L.c (cr := cr) (β := β) (n + Ntail) j (by omega)))
          (L.castLeft h1' (L.castRight h2' (L.id M1)))) =
        L.castRight h5' (L.c (n + Ntail) j (by omega)) := by
      intro M1 M2 hM1 hM2 h1' h2' h3' h4' h5'; subst hM1; subst hM2
      simp only [L.castLeft_rfl, L.castRight_rfl, L.comp_id]
    exact hsub2 _ _ (by omega) (by omega) h1 h2 h3 h4 h5
  exact hsub (rGen (.c n j hj)) (rWord (.cons (.c n j hj) (.nil (n + 2)))) hr0
    rfl _ _ _ rfl _

private theorem rhoWord_single_cdag_pos {n j Ntail : Nat} (hj1 : 1 ≤ j) (hj : j < n + 2) :
    rhoWord (cr := cr) (β := β) (.cons (.cdag n j hj) (.nil n)) Ntail =
    L.castRight (by dsimp [rWord]; rw [rGen_cdag_pos hj1 hj]; dsimp [L.twoMul] :
        n + Ntail = n + Ntail + L.twoMul (rWord (.cons (.cdag n j hj) (.nil n))))
      (L.castLeft (by omega : n + Ntail + 2 = n + 2 + Ntail) (L.cdag (n + Ntail) j (by omega))) := by
  dsimp [rhoWord]
  rw [rhoGen_cdag_pos hj1 hj]
  have hr0 : rGen (.cdag n j hj) = 0 := rGen_cdag_pos hj1 hj
  have hsub : ∀ (r0 r_all : Nat) (hr0' : r0 = 0) (hr_all : r_all = r0)
      (h0 : n + Ntail + 2 = n + 2 + Ntail)
      (h1 : n + (Ntail + L.twoMul r0) = n + Ntail + L.twoMul r0)
      (h2 : n + (Ntail + L.twoMul r0) = n + Ntail + L.twoMul r0)
      (h3 : n + Ntail = n + Ntail + L.twoMul r0)
      (h4 : n + Ntail + L.twoMul r0 = n + Ntail + L.twoMul r_all)
      (h5 : n + Ntail = n + Ntail + L.twoMul r_all),
      L.castRight h4 (L.comp (L.castLeft h0 (L.castRight h3 (L.cdag (cr := cr) (β := β) (n + Ntail) j (by omega))))
        (L.castLeft h1 (L.castRight h2 (L.id (n + (Ntail + L.twoMul r0)))))) =
      L.castRight h5 (L.castLeft h0 (L.cdag (n + Ntail) j (by omega))) := by
    intro r0 r_all hr0' hr_all h0 h1 h2 h3 h4 h5; subst hr_all; subst hr0'
    dsimp [L.twoMul]
    have hsub2 : ∀ (M1 M2 : Nat) (hM1 : M1 = n + Ntail) (hM2 : M2 = n + Ntail)
        (h1' : M1 = M2) (h2' : M1 = M2) (h3' : n + Ntail = M2)
        (h4' : M2 = M2) (h5' : n + Ntail = M2),
        L.castRight h4' (L.comp (L.castLeft h0 (L.castRight h3' (L.cdag (cr := cr) (β := β) (n + Ntail) j (by omega))))
          (L.castLeft h1' (L.castRight h2' (L.id M1)))) =
        L.castRight h5' (L.castLeft h0 (L.cdag (n + Ntail) j (by omega))) := by
      intro M1 M2 hM1 hM2 h1' h2' h3' h4' h5'; subst hM1; subst hM2
      simp only [L.castLeft_rfl, L.castRight_rfl, L.comp_id]
    exact hsub2 _ _ (by omega) (by omega) h1 h2 h3 h4 h5
  exact hsub (rGen (.cdag n j hj)) (rWord (.cons (.cdag n j hj) (.nil n))) hr0
    rfl _ _ _ _ rfl _

theorem snocPullDiag_c_left (fs : List (Family cr β)) (B : Family cr β)
    {N N'A Nb : Nat} (hNb : B.adm Nb) {Ns₁ Ns₂ : List Nat} (hNs₁ : mFoldAdm fs Ns₁)
    (d : L cr β N (N'A + Nb)) {v₁ : MFamVec fs Ns₁} {v₂ : MFamVec fs Ns₂}
    (j : Nat) (hc : MVecC 0 j v₁ v₂) (uB : B.Obj Nb)
    (dA : L cr β N'A (L.sumAcc 0 Ns₂)) :
    (snocPullDiag fs B hNb hNs₁ d v₁ uB).toFun
      (L.comp dA (L.castRight hc.sum.symm (L.c (L.sumAcc 0 Ns₂) j (by have := hc.bound; omega)))) =
    (snocPullDiag fs B hNb (hc.adm hNs₁) d v₂ uB).toFun dA := by
  let compR : RLinMap (L.rmod N'A (L.sumAcc 0 Ns₂)) (QuotMod.rmod (rel := MRel (fs ++ [B]) N)) := {
    toFun := fun x => (snocPullDiag fs B hNb hNs₁ d v₁ uB).toFun
      (L.comp x (L.castRight hc.sum.symm (L.c (L.sumAcc 0 Ns₂) j (by have := hc.bound; omega))))
    map_add := fun x y => by
      rw [L.comp_add_left, (snocPullDiag fs B hNb hNs₁ d v₁ uB).map_add]
    map_smul := fun r x => by
      rw [L.comp_smul_left, (snocPullDiag fs B hNb hNs₁ d v₁ uB).map_smul] }
  exact QuotMod.ext_of _ (φ := compR) (ψ := snocPullDiag fs B hNb (hc.adm hNs₁) d v₂ uB) (fun wA => by
      dsimp only [compR]
      have hj1 : 1 ≤ j := by have := hc.bound; omega
      have hjb : j ≤ L.sumAcc 0 Ns₂ + 1 := hc.bound.2
      let wc : Word (L.sumAcc 0 Ns₂) (L.sumAcc 0 Ns₂ + 2) :=
        .cons (.c (L.sumAcc 0 Ns₂) j (by omega)) (.nil _)
      have hwc : L.ofWord wc = L.c (cr := cr) (β := β) (L.sumAcc 0 Ns₂) j (by omega) := rfl
      rw [← hwc, L.comp_castRight, L.comp_ofWord]
      rw [snocPullDiag_castRight_word fs B hNb hNs₁ hc.sum.symm d v₁ uB (wA.append wc)]
      have hrc : rWord wc = 0 := by dsimp [wc, rWord]; rw [rGen_c_pos hj1]
      have hrw : rWord (wA.append wc) = rWord wA := by rw [rWord_append, hrc]; omega
      have hm := mFoldOf_snoc_castNb fs B (by rw [hrw] :
          Nb + L.twoMul (rWord (wA.append wc)) = Nb + L.twoMul (rWord wA)) hNs₁
        (adm_add_twoMul B hNb (rWord (wA.append wc))) (adm_add_twoMul B hNb (rWord wA))
        (L.comp d (L.castRight (by rw [L.sumAcc_append]; simp [L.sumAcc]; have := hc.sum; omega :
          L.sumAcc 0 Ns₂ + 2 + Nb + L.twoMul (rWord (wA.append wc)) =
            L.sumAcc 0 (Ns₁ ++ [Nb + L.twoMul (rWord (wA.append wc))]))
          (rhoWord (wA.append wc) Nb)))
        v₁ (B.act (L.cdag0Pow Nb (rWord (wA.append wc))) uB)
      rw [hm, cdag0Pow_cast_eq B hrw (by rw [hrw]) uB]
      have hdiag : L.castRight (by rw [hrw])
          (L.comp d (L.castRight (by rw [L.sumAcc_append]; simp [L.sumAcc]; have := hc.sum; omega :
            L.sumAcc 0 Ns₂ + 2 + Nb + L.twoMul (rWord (wA.append wc)) =
              L.sumAcc 0 (Ns₁ ++ [Nb + L.twoMul (rWord (wA.append wc))]))
            (rhoWord (wA.append wc) Nb))) =
          L.comp (L.comp d (L.castRight (by rw [L.sumAcc_append]; simp [L.sumAcc]; omega :
              L.sumAcc 0 Ns₂ + Nb + L.twoMul (rWord wA) = L.sumAcc 0 (Ns₂ ++ [Nb + L.twoMul (rWord wA)]))
              (rhoWord wA Nb)))
            (L.castRight (MVecC.of_left hc (B.act (L.cdag0Pow Nb (rWord wA)) uB)).sum.symm
              (L.c (L.sumAcc 0 (Ns₂ ++ [Nb + L.twoMul (rWord wA)])) j
                (by have := (MVecC.of_left hc (B.act (L.cdag0Pow Nb (rWord wA)) uB)).bound; omega))) := by
        rw [rhoWord_append, rhoWord_single_c_pos hj1 (by omega)]
        have hsub_diag : ∀ (P1 P2 K1 K2 K2m K3 K4 : Nat)
            (hP1 : P1 = P2) (hK1 : K1 = P2) (hK2 : K2 = P2 + 2) (hK2m : K2m = K2)
            (hK3 : K3 = K2) (hK4 : K4 = K2)
            (hj_P2 : j < P2 + 2) (hj_K1 : j < K1 + 2)
            (rA : L cr β (N'A + Nb) P1) (c0 : L cr β P2 (P2 + 2))
            (hc2 : P2 = P1) (hc3 : P2 + 2 = K2) (hc4 : K2 = K2m) (hc5 : K2m = K3) (hc6 : K3 = K4)
            (hc7 : P1 = K1) (hc8 : K1 + 2 = K4)
            (hc0 : c0 = L.c P2 j hj_P2),
            L.castRight hc6 (L.comp d (L.castRight hc5 (L.castRight hc4 (L.comp rA
              (L.castLeft hc2 (L.castRight hc3 c0)))))) =
            L.comp (L.comp d (L.castRight hc7 rA))
              (L.castRight hc8 (L.c K1 j hj_K1)) := by
          intro P1 P2 K1 K2 K2m K3 K4 hP1 hK1 hK2 hK2m hK3 hK4 hj_P2 hj_K1 rA c0 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc0
          subst hP1; subst hK1; subst hK2m; subst hK3; subst hK4; subst hK2; subst hc0
          simp only [L.castRight_rfl, L.castLeft_rfl, L.comp_assoc]
        exact hsub_diag (L.sumAcc 0 Ns₂ + Nb + L.twoMul (rWord wA)) (L.sumAcc 0 Ns₂ + (Nb + L.twoMul (rWord wA)))
          (L.sumAcc 0 (Ns₂ ++ [Nb + L.twoMul (rWord wA)]))
          (L.sumAcc 0 Ns₂ + 2 + (Nb + L.twoMul (rWord wA)) + L.twoMul (rWord wc))
          (L.sumAcc 0 Ns₂ + 2 + Nb + L.twoMul (rWord (wA.append wc)))
          (L.sumAcc 0 (Ns₁ ++ [Nb + L.twoMul (rWord (wA.append wc))]))
          (L.sumAcc 0 (Ns₁ ++ [Nb + L.twoMul (rWord wA)]))
          (by omega) (by rw [L.sumAcc_append]; try simp [L.sumAcc])
          (by rw [hrc]; dsimp [L.twoMul]; omega) (by rw [hrc, hrw]; dsimp [L.twoMul]; omega)
          (by rw [L.sumAcc_append]; simp [L.sumAcc]; have := hc.sum; rw [hrc, hrw]; dsimp [L.twoMul]; omega)
          (by rw [L.sumAcc_append]; simp [L.sumAcc]; have := hc.sum; rw [hrc]; dsimp [L.twoMul]; omega)
          (by omega) (by rw [L.sumAcc_append]; simp [L.sumAcc]; omega)
          (rhoWord wA Nb) (L.c (L.sumAcc 0 Ns₂ + (Nb + L.twoMul (rWord wA))) j (by omega))
          _ (by rw [hrc]; dsimp [L.twoMul]; omega) _ _ _ _ _ rfl
      rw [hdiag]
      exact QuotMod.sound (MRel.rel_a (mFoldAdm_snoc hNs₁ (adm_add_twoMul B hNb (rWord wA))) j
        (MVecC.of_left hc (B.act (L.cdag0Pow Nb (rWord wA)) uB)) _)) dA

private theorem snocPullDiag_comp_cdag_word (fs : List (Family cr β)) (B : Family cr β)
    {N N'A Nb M : Nat} (hNb : B.adm Nb) {Ns₁ : List Nat} (hNs₁ : mFoldAdm fs Ns₁)
    (hM : M = L.sumAcc 0 Ns₁ + 2) (d : L cr β N (N'A + Nb)) (vec₁ : MFamVec fs Ns₁) (uB : B.Obj Nb)
    (j : Nat) (_hj1 : 1 ≤ j) (hj : j ≤ L.sumAcc 0 Ns₁ + 1)
    (wA : Word N'A M) :
    (snocPullDiag fs B hNb hNs₁ d vec₁ uB).toFun
      (L.comp (L.ofWord wA) (L.castLeft hM.symm (L.cdag (L.sumAcc 0 Ns₁) j (by omega)))) =
    (snocPullDiag fs B hNb hNs₁ d vec₁ uB).toFun
      (L.ofWord (Word.append (hM ▸ wA) (.cons (.cdag (L.sumAcc 0 Ns₁) j (by omega)) (.nil _)))) := by
  subst hM
  rw [L.castLeft_rfl]
  change (snocPullDiag fs B hNb hNs₁ d vec₁ uB).toFun
    (L.comp (L.ofWord wA) (L.ofWord (.cons (.cdag (L.sumAcc 0 Ns₁) j (by omega)) (.nil _)))) = _
  rw [L.comp_ofWord]

theorem snocPullDiag_cdag_left (fs : List (Family cr β)) (B : Family cr β)
    {N N'A Nb : Nat} (hNb : B.adm Nb) {Ns₁ Ns₂ : List Nat} (hNs₁ : mFoldAdm fs Ns₁)
    (d : L cr β N (N'A + Nb)) {v₁ : MFamVec fs Ns₁} {v₂ : MFamVec fs Ns₂}
    (j : Nat) (hc : MVecCdag 0 j v₁ v₂) (uB : B.Obj Nb)
    (dA : L cr β N'A (L.sumAcc 0 Ns₂)) :
    (snocPullDiag fs B hNb hNs₁ d v₁ uB).toFun
      (L.comp dA (L.castLeft hc.sum.symm (L.cdag (L.sumAcc 0 Ns₁) j (by have := hc.bound; omega)))) =
    (snocPullDiag fs B hNb (hc.adm hNs₁) d v₂ uB).toFun dA := by
  let compR : RLinMap (L.rmod N'A (L.sumAcc 0 Ns₂)) (QuotMod.rmod (rel := MRel (fs ++ [B]) N)) := {
    toFun := fun x => (snocPullDiag fs B hNb hNs₁ d v₁ uB).toFun
      (L.comp x (L.castLeft hc.sum.symm (L.cdag (L.sumAcc 0 Ns₁) j (by have := hc.bound; omega))))
    map_add := fun x y => by
      rw [L.comp_add_left, (snocPullDiag fs B hNb hNs₁ d v₁ uB).map_add]
    map_smul := fun r x => by
      rw [L.comp_smul_left, (snocPullDiag fs B hNb hNs₁ d v₁ uB).map_smul] }
  exact QuotMod.ext_of _ (φ := compR) (ψ := snocPullDiag fs B hNb (hc.adm hNs₁) d v₂ uB) (fun wA => by
      dsimp only [compR]
      have hj1 : 1 ≤ j := by have := hc.bound; omega
      have hjb : j ≤ L.sumAcc 0 Ns₁ + 1 := hc.bound.2
      change (snocPullDiag fs B hNb hNs₁ d v₁ uB).toFun
          (L.comp (L.ofWord wA) (L.castLeft hc.sum.symm (L.cdag (L.sumAcc 0 Ns₁) j (by omega)))) = _
      rw [snocPullDiag_comp_cdag_word fs B hNb hNs₁ hc.sum d v₁ uB j hj1 hjb wA]
      have hcdag_word : ∀ (w0 : Word N'A (L.sumAcc 0 Ns₁ + 2)),
          (snocPullDiag fs B hNb hNs₁ d v₁ uB).toFun
            (L.ofWord (w0.append (.cons (.cdag (L.sumAcc 0 Ns₁) j (by omega)) (.nil _)))) =
          mFoldOf (fs ++ [B]) ⟨Ns₂ ++ [Nb + L.twoMul (rWord w0)],
            mFoldAdm_snoc (hc.adm hNs₁) (adm_add_twoMul B hNb (rWord w0)),
            L.comp d (L.castRight (by rw [L.sumAcc_append]; simp [L.sumAcc]; have := hc.sum; omega :
              (L.sumAcc 0 Ns₁ + 2) + Nb + L.twoMul (rWord w0) = L.sumAcc 0 (Ns₂ ++ [Nb + L.twoMul (rWord w0)]))
              (rhoWord w0 Nb)),
            v₂.snoc (B.act (L.cdag0Pow Nb (rWord w0)) uB)⟩ := by
        intro w0
        let wd : Word (L.sumAcc 0 Ns₁ + 2) (L.sumAcc 0 Ns₁) :=
          .cons (.cdag (L.sumAcc 0 Ns₁) j (by omega)) (.nil _)
        change snocPullWord fs B hNb hNs₁ d v₁ uB (w0.append wd) = _
        dsimp only [snocPullWord]
        have hrd : rWord wd = 0 := by dsimp [wd, rWord]; rw [rGen_cdag_pos hj1]
        have hrw : rWord (w0.append wd) = rWord w0 := by rw [rWord_append, hrd]; omega
        have hm := mFoldOf_snoc_castNb fs B (by rw [hrw] :
            Nb + L.twoMul (rWord (w0.append wd)) = Nb + L.twoMul (rWord w0)) hNs₁
          (adm_add_twoMul B hNb (rWord (w0.append wd))) (adm_add_twoMul B hNb (rWord w0))
          (L.comp d (L.castRight (by rw [L.sumAcc_append]; simp [L.sumAcc]; omega :
            L.sumAcc 0 Ns₁ + Nb + L.twoMul (rWord (w0.append wd)) =
              L.sumAcc 0 (Ns₁ ++ [Nb + L.twoMul (rWord (w0.append wd))]))
            (rhoWord (w0.append wd) Nb)))
          v₁ (B.act (L.cdag0Pow Nb (rWord (w0.append wd))) uB)
        rw [hm, cdag0Pow_cast_eq B hrw (by rw [hrw]) uB]
        have hdiag : L.castRight (by rw [hrw])
            (L.comp d (L.castRight (by rw [L.sumAcc_append]; simp [L.sumAcc]; omega :
              L.sumAcc 0 Ns₁ + Nb + L.twoMul (rWord (w0.append wd)) =
                L.sumAcc 0 (Ns₁ ++ [Nb + L.twoMul (rWord (w0.append wd))]))
              (rhoWord (w0.append wd) Nb))) =
            L.comp (L.comp d (L.castRight (by rw [L.sumAcc_append]; simp [L.sumAcc]; have := hc.sum; omega :
                (L.sumAcc 0 Ns₁ + 2) + Nb + L.twoMul (rWord w0) = L.sumAcc 0 (Ns₂ ++ [Nb + L.twoMul (rWord w0)]))
                (rhoWord w0 Nb)))
              (L.castLeft (MVecCdag.of_left hc (B.act (L.cdag0Pow Nb (rWord w0)) uB)).sum.symm
                (L.cdag (L.sumAcc 0 (Ns₁ ++ [Nb + L.twoMul (rWord w0)])) j
                  (by have := (MVecCdag.of_left hc (B.act (L.cdag0Pow Nb (rWord w0)) uB)).bound; omega))) := by
          rw [rhoWord_append, rhoWord_single_cdag_pos hj1 (by omega)]
          have hsub_diag : ∀ (P1 P2 K1 K1m K2 K2m K3 K4 : Nat)
              (hP1 : P1 = P2 + 2) (hK1 : K1 = P2) (hK1m : K1m = K1) (hK2m : K2m = P2 + 2) (hK2 : K2 = K2m)
              (hK3 : K3 = K1) (hK4 : K4 = K1)
              (hj_P2 : j < P2 + 2) (hj_K4 : j < K4 + 2)
              (rA : L cr β (N'A + Nb) P1) (cd0 : L cr β (P2 + 2) P2)
              (hc1 : P2 = K1) (hc2 : K1 = K1m) (hc3 : K1m = K3) (hc4 : K3 = K4)
              (hc5 : P1 = K2) (hc6 : K4 + 2 = K2) (hc7 : P2 + 2 = K2m) (hc8 : K2m = P1)
              (hcd : cd0 = L.cdag P2 j hj_P2),
              L.castRight hc4 (L.comp d (L.castRight hc3 (L.castRight hc2 (L.comp rA
                (L.castLeft hc8 (L.castRight hc1 (L.castLeft hc7 cd0))))))) =
              L.comp (L.comp d (L.castRight hc5 rA))
                (L.castLeft hc6 (L.cdag K4 j hj_K4)) := by
            intro P1 P2 K1 K1m K2 K2m K3 K4 hP1 hK1 hK1m hK2m hK2 hK3 hK4 hj_P2 hj_K4 rA cd0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hcd
            subst hP1; subst hK1m; subst hK1; subst hK3; subst hK4; subst hK2; subst hK2m; subst hcd
            simp only [L.castRight_rfl, L.castLeft_rfl, L.comp_assoc]
          exact hsub_diag (L.sumAcc 0 Ns₁ + 2 + Nb + L.twoMul (rWord w0)) (L.sumAcc 0 Ns₁ + (Nb + L.twoMul (rWord w0)))
            (L.sumAcc 0 Ns₁ + (Nb + L.twoMul (rWord w0)) + L.twoMul (rWord wd))
            (L.sumAcc 0 Ns₁ + Nb + L.twoMul (rWord (w0.append wd)))
            (L.sumAcc 0 (Ns₂ ++ [Nb + L.twoMul (rWord w0)]))
            (L.sumAcc 0 Ns₁ + 2 + (Nb + L.twoMul (rWord w0)))
            (L.sumAcc 0 (Ns₁ ++ [Nb + L.twoMul (rWord (w0.append wd))]))
            (L.sumAcc 0 (Ns₁ ++ [Nb + L.twoMul (rWord w0)]))
            (by omega) (by rw [hrd]; dsimp [L.twoMul]) (by rw [hrd, hrw]; dsimp [L.twoMul]; omega) (by omega)
            (by rw [L.sumAcc_append]; simp [L.sumAcc]; have := hc.sum; omega)
            (by rw [L.sumAcc_append]; simp [L.sumAcc]; rw [hrd, hrw]; dsimp [L.twoMul])
            (by rw [L.sumAcc_append]; simp [L.sumAcc]; rw [hrd]; try dsimp [L.twoMul])
            (by omega) (by rw [L.sumAcc_append]; simp [L.sumAcc]; omega)
            (rhoWord w0 Nb) (L.cdag (L.sumAcc 0 Ns₁ + (Nb + L.twoMul (rWord w0))) j (by omega))
            _ _ _ _ _ _ _ _ rfl
        rw [hdiag]
        exact QuotMod.sound (MRel.rel_b (mFoldAdm_snoc hNs₁ (adm_add_twoMul B hNb (rWord w0))) j
          (MVecCdag.of_left hc (B.act (L.cdag0Pow Nb (rWord w0)) uB)) _)
      have hsub : ∀ (M : Nat) (hM : M = L.sumAcc 0 Ns₁ + 2) (hM2 : M = L.sumAcc 0 Ns₂) (w0 : Word N'A M),
          (snocPullDiag fs B hNb hNs₁ d v₁ uB).toFun
            (L.ofWord (Word.append (hM ▸ w0) (.cons (.cdag (L.sumAcc 0 Ns₁) j (by omega)) (.nil _)))) =
          (snocPullDiag fs B hNb (hc.adm hNs₁) d v₂ uB).toFun (L.ofWord (hM2 ▸ w0)) := by
        intro M hM hM2 w0
        have hof_cast : ∀ (K : Nat) (hK : M = K) (w : Word N'A M),
            L.ofWord (cr := cr) (β := β) (hK ▸ w) = L.castRight hK (L.ofWord w) := by
          intro K hK w; subst hK; rfl
        rw [hof_cast (L.sumAcc 0 Ns₂) hM2 w0]
        subst hM
        rw [hcdag_word w0]
        rw [snocPullDiag_castRight_word fs B hNb (hc.adm hNs₁) hM2 d v₂ uB w0]
      exact hsub (L.sumAcc 0 Ns₂) hc.sum rfl wA) dA

private def cChainWord (b₁ b₂ : Nat) : (Ns : List Nat) → L.cChainOk b₁ b₂ Ns →
    Word (L.sumAcc b₁ Ns) (L.sumAcc b₁ Ns + L.twoMul Ns.length)
  | [], _ => .nil b₁
  | N :: rest, h =>
    Word.append (cChainWord (b₁ + N) (b₂ + N) rest h.2)
      (.cons (.c (L.sumAcc (b₁ + N) rest + L.twoMul rest.length) b₂
        (by have := L.twoMul_eq rest.length; have := h.1; omega)) (.nil _))

private theorem ofWord_cChainWord (b₁ b₂ : Nat) (Ns : List Nat) (h : L.cChainOk b₁ b₂ Ns) :
    L.ofWord (cr := cr) (β := β) (cChainWord b₁ b₂ Ns h) = L.cChainAt b₁ b₂ Ns h := by
  induction Ns generalizing b₁ b₂ with
  | nil => rfl
  | cons N rest ih =>
    dsimp only [cChainWord, L.cChainAt]
    rw [← L.comp_ofWord, ih]
    rfl

private theorem rWord_cChainWord (b₁ b₂ : Nat) (hb2 : 1 ≤ b₂) (Ns : List Nat) (h : L.cChainOk b₁ b₂ Ns) :
    rWord (cChainWord b₁ b₂ Ns h) = 0 := by
  induction Ns generalizing b₁ b₂ with
  | nil => rfl
  | cons N rest ih =>
    dsimp only [cChainWord]
    rw [rWord_append, ih (b₁ + N) (b₂ + N) (by omega) h.2]
    dsimp [rWord]; rw [rGen_c_pos hb2 (by omega)]

private theorem rhoWord_cChainWord (b₁ b₂ Nb : Nat) (hb2 : 1 ≤ b₂) (Ns : List Nat)
    (h1 : L.cChainOk b₁ b₂ Ns) (h2 : L.cChainOk (b₁ + Nb) b₂ Ns) :
    rhoWord (cr := cr) (β := β) (cChainWord b₁ b₂ Ns h1) Nb =
    L.castLeft (by rw [L.sumAcc_add] :
        L.sumAcc (b₁ + Nb) Ns = L.sumAcc b₁ Ns + Nb)
      (L.castRight (by
          have hr := rWord_cChainWord b₁ b₂ hb2 Ns h1
          rw [hr, L.sumAcc_add]; dsimp [L.twoMul]; omega :
          L.sumAcc (b₁ + Nb) Ns + L.twoMul Ns.length =
          L.sumAcc b₁ Ns + L.twoMul Ns.length + Nb + L.twoMul (rWord (cChainWord b₁ b₂ Ns h1)))
        (L.cChainAt (b₁ + Nb) b₂ Ns h2)) := by
  induction Ns generalizing b₁ b₂ with
  | nil =>
    dsimp [cChainWord, rhoWord, L.cChainAt, L.sumAcc, rWord, L.twoMul]
  | cons N rest ih =>
    dsimp only [cChainWord, L.cChainAt]
    rw [rhoWord_append]
    have hr := rWord_cChainWord (b₁ + N) (b₂ + N) (by omega) rest h1.2
    have h2sub : L.cChainOk (b₁ + N + Nb) (b₂ + N) rest := by
      have h' := h2.2
      rw [show b₁ + Nb + N = b₁ + N + Nb by omega] at h'; exact h'
    have ih' := ih (b₁ + N) (b₂ + N) (by omega) h1.2 h2sub
    let wg : Word (L.sumAcc (b₁ + N) rest + L.twoMul rest.length)
                  (L.sumAcc (b₁ + N) rest + L.twoMul rest.length + 2) :=
      .cons (.c (L.sumAcc (b₁ + N) rest + L.twoMul rest.length) b₂
        (by have := L.twoMul_eq rest.length; have := h1.1; omega)) (.nil _)
    have hrg : rWord wg = 0 := by dsimp [wg, rWord]; rw [rGen_c_pos hb2 (by omega)]
    have hrho_g : rhoWord (cr := cr) (β := β) wg (Nb + L.twoMul (rWord (cChainWord (b₁ + N) (b₂ + N) rest h1.2))) =
        L.castRight (by rw [hr, hrg]; dsimp [L.twoMul]; omega :
          L.sumAcc (b₁ + N) rest + L.twoMul rest.length + (Nb + L.twoMul (rWord (cChainWord (b₁ + N) (b₂ + N) rest h1.2))) + 2 =
          L.sumAcc (b₁ + N) rest + L.twoMul rest.length + 2 + (Nb + L.twoMul (rWord (cChainWord (b₁ + N) (b₂ + N) rest h1.2))) + L.twoMul (rWord wg))
          (L.c (L.sumAcc (b₁ + N) rest + L.twoMul rest.length + (Nb + L.twoMul (rWord (cChainWord (b₁ + N) (b₂ + N) rest h1.2))))
            b₂ (by have := L.twoMul_eq rest.length; have := h1.1; omega)) :=
      rhoWord_single_c_pos hb2 (by have := L.twoMul_eq rest.length; have := h1.1; omega)
    rw [ih', hrho_g]
    have hr2 : L.twoMul (rWord (cChainWord (b₁ + N) (b₂ + N) rest h1.2)) = 0 := by rw [hr]
    have e1 := L.sumAcc_add (b₁ + N) Nb rest
    have e2 : L.sumAcc (b₁ + Nb + N) rest = L.sumAcc (b₁ + N) rest + Nb := by
      rw [show b₁ + Nb + N = b₁ + N + Nb by omega]; exact e1
    have e3 : L.sumAcc b₁ (N :: rest) = L.sumAcc (b₁ + N) rest := rfl
    have e9 : L.sumAcc (b₁ + Nb) (N :: rest) = L.sumAcc (b₁ + Nb + N) rest := rfl
    have e4 : L.twoMul (N :: rest).length = L.twoMul rest.length + 2 := rfl
    have e8 : rWord ((cChainWord (b₁ + N) (b₂ + N) rest h1.2).append wg) = 0 := by
      rw [rWord_append, hr, hrg]
    have e7 : L.twoMul (rWord ((cChainWord (b₁ + N) (b₂ + N) rest h1.2).append wg)) = 0 := by rw [e8]
    have hrg2 : L.twoMul (rWord (Word.cons (Gen.c (L.sumAcc (b₁ + N) rest + L.twoMul rest.length) b₂
        (by have := L.twoMul_eq rest.length; have := h1.1; omega)) (Word.nil _))) = 0 := by
      change L.twoMul (rWord wg) = 0; rw [hrg]
    apply eq_of_heq
    refine (L.castRight_heq _ _).trans ?_
    refine HEq.trans ?_ (HEq.symm ((L.castLeft_heq _ _).trans (L.castRight_heq _ _)))
    refine L.comp_heq ?_ ?_ ?_ _ _ _ _
      ((L.castLeft_heq _ _).trans ((L.castRight_heq _ _).trans (L.cChainAt_heq ?_ _ _ _)))
      ((L.castLeft_heq _ _).trans ((L.castRight_heq _ _).trans (L.c_heq ?_ _ _)))
    all_goals omega

private theorem mfvec_cast_pair {F : Family cr β} {rest : List (Family cr β)}
    {na : Nat} {Ns₁ Ns₂ : List Nat} (h : Ns₁ = Ns₂) (h' : na :: Ns₁ = na :: Ns₂)
    (u : F.Obj na) (v : MFamVec rest Ns₁) :
    MFamVec.cast (fs := F :: rest) h' (u, v) = (u, MFamVec.cast h v) := by
  subst h; rfl

private theorem snoc_mapCdags0_cast {F : Family cr β} {rest : List (Family cr β)} {B : Family cr β}
    {na Nb : Nat} {rNs : List Nat}
    (u : F.Obj (na + 1)) (rVec : MFamVec rest rNs) (v : B.Obj Nb)
    (hEq : (na + 1) :: (rNs ++ [Nb]).map (· + 2) = ((na + 1) :: rNs.map (· + 2)) ++ [Nb + 2]) :
    MFamVec.cast (fs := (F :: rest) ++ [B]) hEq (u, (rVec.snoc v).mapCdags0) =
    MFamVec.snoc (fs := F :: rest) (u, rVec.mapCdags0) (B.act (L.cdag Nb 0 (by omega)) v) := by
  have h1 : (rNs ++ [Nb]).map (· + 2) = rNs.map (· + 2) ++ [Nb + 2] := List.map_append
  have hsub : ∀ (L1 L2 : List Nat) (hL : L1 = L2)
      (w : MFamVec (rest ++ [B]) L1) (w' : MFamVec (rest ++ [B]) L2)
      (hw : w = MFamVec.cast hL.symm w')
      (hEq' : (na + 1) :: L1 = (na + 1) :: L2),
      MFamVec.cast (fs := (F :: rest) ++ [B]) hEq' (u, w) = (u, w') := by
    intro L1 L2 hL w w' hw hEq'
    subst hL; rw [hw]; rfl
  exact hsub _ _ h1 (rVec.snoc v).mapCdags0 (rVec.mapCdags0.snoc (B.act (L.cdag Nb 0 (by omega)) v))
    (MFamVec.mapCdags0_snoc rVec v) hEq

theorem snocPullDiag_rel_c_nil (F : Family cr β) (rest : List (Family cr β)) (B : Family cr β)
    {N na Nb : Nat} (hNb : B.adm Nb) {rNs : List Nat}
    (hNs : mFoldAdm (F :: rest) ((na + 1) :: rNs))
    (hNs' : mFoldAdm (F :: rest) ((na + 1) :: rNs.map (· + 2)))
    (d : L cr β N (L.sumAcc 0 ((na + 1) :: rNs) + Nb))
    (u₁ : F.Obj (na + 1)) (rVec : MFamVec rest rNs) (uB : B.Obj Nb) :
    (snocPullDiag (F :: rest) B hNb hNs d (u₁, rVec) uB).toFun
      (L.om (L.sumAcc 0 ((na + 1) :: rNs))) =
    (snocPullDiag (F :: rest) B hNb hNs' d (F.act (L.om (na + 1)) u₁, rVec.mapCdags0) uB).toFun
      (L.castLeft (by simp [L.sumAcc] : L.sumAcc (na + 1) rNs = L.sumAcc 0 ((na + 1) :: rNs))
        (L.castRight (by
            rw [show L.sumAcc 0 ((na + 1) :: rNs.map (· + 2)) = L.sumAcc (na + 1) (rNs.map (· + 2)) by simp [L.sumAcc]]
            rw [sumAcc_map_add2] :
            L.sumAcc (na + 1) rNs + L.twoMul rNs.length =
            L.sumAcc 0 ((na + 1) :: rNs.map (· + 2)))
          (L.cChainAt (na + 1) (na + 1) rNs (L.cChainOk_le (na + 1) (na + 1) (by omega) rNs)))) := by
  let S := L.sumAcc 0 ((na + 1) :: rNs)
  have hS_def : S = L.sumAcc (na + 1) rNs := by simp [S, L.sumAcc]
  have hS_pos : 1 ≤ S := by rw [hS_def]; have := L.le_sumAcc (na + 1) rNs; omega
  let S_map := L.sumAcc 0 ((na + 1) :: rNs.map (· + 2))
  have hSmap_eq : S_map = S + L.twoMul rNs.length := by
    have h1 : S_map = L.sumAcc (na + 1) (rNs.map (· + 2)) := by simp [S_map, L.sumAcc]
    rw [h1, sumAcc_map_add2, ← hS_def]
  have htm_r := L.twoMul_eq rNs.length
  -- LHS reduction via w_om
  let w_om : Word S S := .cons (.c S 0 (by omega)) (.cons (.cdag S (S + 1) (by omega)) (.nil S))
  have hw_om : L.ofWord (cr := cr) (β := β) w_om = L.om S := by
    change L.comp (L.c S 0 (by omega)) (L.cdag S (S + 1) (by omega)) = L.om S
    exact (L.om_eq_c0_cdag_last S).symm
  have hr_om : rWord w_om = 1 := by
    dsimp [w_om, rWord]
  have hrho_om : rhoWord (cr := cr) (β := β) w_om Nb =
      L.castRight (by rw [hr_om]; rfl :
        S + (Nb + 2) = S + Nb + L.twoMul (rWord w_om))
        (L.c (S + Nb) 0 (by omega)) := by
    change rhoWord (cr := cr) (β := β) (w2 (.c S 0 (by omega)) (.cdag S (S + 1) (by omega))) Nb = _
    rw [rhoWord_w2_c0_cdag S (S + 1) Nb (by omega) (by omega)]
    congr 1
    rw [L.comp_assoc, L.c_cdag_adj2 (S + Nb + 2) (S + 1) (by omega) (by omega), L.comp_id]
  rw [← hw_om, snocPullDiag_ofWord]
  dsimp only [snocPullWord]
  have hmL_sub : ∀ (r0 : Nat) (hr0 : r0 = 1)
      (rh : L cr β (S + Nb) (S + Nb + L.twoMul r0))
      (hrh : rh = L.castRight (by rw [hr0]) (L.c (S + Nb) 0 (by omega)))
      (h1 : S + Nb + L.twoMul r0 = L.sumAcc 0 (((na + 1) :: rNs) ++ [Nb + L.twoMul r0]))
      (h2 : S + Nb + 2 = L.sumAcc 0 (((na + 1) :: rNs) ++ [Nb + 2])),
      mFoldOf ((F :: rest) ++ [B]) ⟨((na + 1) :: rNs) ++ [Nb + L.twoMul r0],
        mFoldAdm_snoc hNs (adm_add_twoMul B hNb r0),
        L.comp d (L.castRight h1 rh),
        MFamVec.snoc (fs := F :: rest) (u₁, rVec) (B.act (L.cdag0Pow Nb r0) uB)⟩ =
      mFoldOf ((F :: rest) ++ [B]) ⟨((na + 1) :: rNs) ++ [Nb + 2],
        mFoldAdm_snoc hNs (B.adm_add2 hNb),
        L.comp d (L.castRight h2 (L.c (S + Nb) 0 (by omega))),
        MFamVec.snoc (fs := F :: rest) (u₁, rVec) (B.act (L.cdag0Pow Nb 1) uB)⟩ := by
    intro r0 hr0 rh hrh h1 h2; subst hr0; subst hrh
    simp only [L.twoMul, L.castRight_rfl]
  rw [hmL_sub (rWord w_om) hr_om (rhoWord w_om Nb) hrho_om _
    (by rw [L.sumAcc_append]; simp [L.sumAcc]; omega)]
  -- Now diag has L.c (S + Nb) 0
  rw [← L.c_last_om (S + Nb)]
  have hrel_c := MRel.rel_c (F := F) (rest := rest ++ [B]) (N := N) (na := na) (rNs := rNs ++ [Nb + 2])
    (mFoldAdm_snoc hNs (B.adm_add2 hNb))
    (by
      have h' := mFoldAdm_snoc hNs' (B.adm_add2 (B.adm_add2 hNb))
      rw [show ((na + 1) :: rNs.map (· + 2)) ++ [Nb + 2 + 2] = (na + 1) :: (rNs ++ [Nb + 2]).map (· + 2) by
        rw [List.map_append]; rfl] at h'
      exact h')
    (L.comp d (L.castRight (by rw [L.sumAcc_append]; simp [L.sumAcc]; omega :
      S + Nb + 2 = L.sumAcc 0 ((na + 1) :: (rNs ++ [Nb + 2])))
      (L.c (S + Nb) (S + Nb + 1) (by omega))))
    u₁ (rVec.snoc (B.act (L.cdag0Pow Nb 1) uB))
  have hm_c : mFoldOf ((F :: rest) ++ [B]) ⟨(na + 1) :: (rNs ++ [Nb + 2]),
        mFoldAdm_snoc hNs (B.adm_add2 hNb), _, _⟩ =
      mFoldOf ((F :: rest) ++ [B]) ⟨(na + 1) :: (rNs ++ [Nb + 2]).map (· + 2), _, _, _⟩ :=
    QuotMod.sound (cr := cr) hrel_c
  -- Align LHS to MRel.rel_c LHS
  have hLHS_align : mFoldOf ((F :: rest) ++ [B]) ⟨((na + 1) :: rNs) ++ [Nb + 2], mFoldAdm_snoc hNs (B.adm_add2 hNb),
      L.comp d (L.castRight (by rw [L.sumAcc_append]; simp [L.sumAcc]; omega :
        S + Nb + 2 = L.sumAcc 0 (((na + 1) :: rNs) ++ [Nb + 2]))
        (L.comp (L.c (S + Nb) (S + Nb + 1) (by omega)) (L.om (S + Nb + 2)))),
      MFamVec.snoc (fs := F :: rest) (u₁, rVec) (B.act (L.cdag0Pow Nb 1) uB)⟩ =
    mFoldOf ((F :: rest) ++ [B]) ⟨(na + 1) :: (rNs ++ [Nb + 2]), mFoldAdm_snoc hNs (B.adm_add2 hNb),
      L.comp (L.comp d (L.castRight (by rw [L.sumAcc_append]; simp [L.sumAcc]; omega :
        S + Nb + 2 = L.sumAcc 0 ((na + 1) :: (rNs ++ [Nb + 2])))
        (L.c (S + Nb) (S + Nb + 1) (by omega))))
        (L.om (L.sumAcc 0 ((na + 1) :: (rNs ++ [Nb + 2])))),
      (u₁, rVec.snoc (B.act (L.cdag0Pow Nb 1) uB))⟩ := by
    congr 1; congr 1
    have hsub_al : ∀ (M : Nat) (hM : M = S + Nb + 2)
        (h1 : S + Nb + 2 = M) (h2 : S + Nb + 2 = M),
        L.comp d (L.castRight h1 (L.comp (L.c (cr := cr) (β := β) (S + Nb) (S + Nb + 1) (by omega)) (L.om (S + Nb + 2)))) =
        L.comp (L.comp d (L.castRight h2 (L.c (S + Nb) (S + Nb + 1) (by omega)))) (L.om M) := by
      intro M hM h1 h2; subst hM; simp only [L.castRight_rfl, L.comp_assoc]
    exact hsub_al (L.sumAcc 0 ((na + 1) :: (rNs ++ [Nb + 2])))
      (by rw [L.sumAcc_append]; simp [L.sumAcc]; omega) _ _
  rw [hLHS_align, hm_c]
  -- Cast list (na + 1) :: (rNs ++ [Nb + 2]).map (+2) to ((na + 1) :: rNs.map (+2)) ++ [Nb + 4]
  have hEq_list : (na + 1) :: (rNs ++ [Nb + 2]).map (· + 2) = ((na + 1) :: rNs.map (· + 2)) ++ [Nb + 4] := by
    rw [List.map_append]; rfl
  have hm_cast := mFoldOf_cast hEq_list
    (by rw [List.map_append]; exact mFoldAdm_snoc hNs' (B.adm_add2 (B.adm_add2 hNb)))
    (mFoldAdm_snoc hNs' (B.adm_add2 (B.adm_add2 hNb)))
    (L.comp (L.comp d (L.castRight (by rw [L.sumAcc_append]; simp [L.sumAcc]; omega :
        S + Nb + 2 = L.sumAcc 0 ((na + 1) :: (rNs ++ [Nb + 2])))
        (L.c (S + Nb) (S + Nb + 1) (by omega))))
      (L.castLeft (by simp [L.sumAcc]) (L.castRight (by
          rw [show L.sumAcc 0 ((na + 1) :: (rNs ++ [Nb + 2]).map (· + 2)) = L.sumAcc (na + 1) ((rNs ++ [Nb + 2]).map (· + 2)) by simp [L.sumAcc]]
          rw [sumAcc_map_add2])
        (L.cChainAt (na + 1) (na + 1) (rNs ++ [Nb + 2]) (L.cChainOk_le (na + 1) (na + 1) (by omega) (rNs ++ [Nb + 2]))))))
    (F.act (L.om (na + 1)) u₁, (rVec.snoc (B.act (L.cdag0Pow Nb 1) uB)).mapCdags0)
  rw [hm_cast, snoc_mapCdags0_cast]
  -- Now simplify B's vector to cdag0Pow Nb 2
  have hB_cdag2 : B.act (L.cdag (Nb + 2) 0 (by omega)) (B.act (L.cdag0Pow Nb 1) uB) =
      B.act (L.cdag0Pow Nb 2) uB := by
    rw [← B.act_comp]; rfl
  rw [hB_cdag2]
  -- Split cChainAt (na + 1) (na + 1) (rNs ++ [Nb + 2]) via cChainAt_snoc
  have hsnoc := L.cChainAt_snoc (cr := cr) (β := β) (na + 1) ((na + 1) + (Nb + 2) + 2) (na + 1)
    rNs (Nb + 2) (by omega)
    (L.cChainOk_le (na + 1) (na + 1) (by omega) (rNs ++ [Nb + 2]))
    (L.cChainOk_le ((na + 1) + (Nb + 2) + 2) (na + 1) (by omega) rNs)
    (by have := L.sumAcc_add 0 (na + 1) rNs; rw [Nat.zero_add] at this; omega)
    (heq := by rw [L.sumAcc_append, L.sumAcc_add ((na + 1) + (Nb + 2)) 2 rNs, L.sumAcc_add (na + 1) (Nb + 2) rNs])
  -- Swap L.c (S + Nb) (S + Nb + 1) ∘ L.c (S + Nb + 2) S = L.c (S + Nb) S ∘ L.c (S + Nb + 2) (S + Nb + 3)
  have hswap := (L.c_c_le (cr := cr) (β := β) (S + Nb) S (S + Nb + 3) (by omega) (by omega) (by omega)).symm
  -- Absorb L.c (S_map + Nb + 2) (S_map + Nb + 3) into B using mFold_snoc_c_cdag0Pow_1 (k = 0)
  have hd1_eq : L.sumAcc ((na + 1) + Nb + 2) rNs + L.twoMul rNs.length = S_map + (Nb + L.twoMul 0 + 2) := by
    rw [L.sumAcc_add (na + 1 + Nb) 2 rNs, L.sumAcc_add (na + 1) Nb rNs, ← hS_def, hSmap_eq]
    dsimp [L.twoMul]; omega
  let d1 : L cr β N (S_map + (Nb + L.twoMul 0 + 2)) :=
    L.comp d (L.castRight hd1_eq
      (L.comp (L.c (S + Nb) S (by omega))
        (L.castLeft (by rw [L.sumAcc_add (na + 1 + Nb) 2 rNs, L.sumAcc_add (na + 1) Nb rNs, ← hS_def] :
            L.sumAcc ((na + 1) + Nb + 2) rNs = S + Nb + 2)
          (L.cChainAt ((na + 1) + Nb + 2) (na + 1) rNs (L.cChainOk_le ((na + 1) + Nb + 2) (na + 1) (by omega) rNs)))))
  have hdiag_mid : L.castRight (by rw [hEq_list] :
        L.sumAcc 0 ((na + 1) :: (rNs ++ [Nb + 2]).map (· + 2)) =
        L.sumAcc 0 (((na + 1) :: rNs.map (· + 2)) ++ [Nb + 4]))
      (L.comp (L.comp d (L.castRight (by rw [L.sumAcc_append]; simp [L.sumAcc]; omega :
          S + Nb + 2 = L.sumAcc 0 ((na + 1) :: (rNs ++ [Nb + 2])))
          (L.c (S + Nb) (S + Nb + 1) (by omega))))
        (L.castLeft (by simp [L.sumAcc]) (L.castRight (by
            rw [show L.sumAcc 0 ((na + 1) :: (rNs ++ [Nb + 2]).map (· + 2)) = L.sumAcc (na + 1) ((rNs ++ [Nb + 2]).map (· + 2)) by simp [L.sumAcc]]
            rw [sumAcc_map_add2])
          (L.cChainAt (na + 1) (na + 1) (rNs ++ [Nb + 2])
          (L.cChainOk_le (na + 1) (na + 1) (by omega) (rNs ++ [Nb + 2])))))) =
      L.comp d1
        (L.castRight (by rw [L.sumAcc_append]; dsimp [L.sumAcc, L.twoMul]; change S_map + (Nb + 0 + 2) + 2 = S_map + (Nb + (0 + 2 + 2)); omega :
            S_map + (Nb + L.twoMul 0 + 2) + 2 = L.sumAcc 0 (((na + 1) :: rNs.map (· + 2)) ++ [Nb + L.twoMul 2]))
          (L.c (S_map + (Nb + L.twoMul 0 + 2)) ((Nb + 0 + 3) + S_map) (by omega))) := by
    rw [hsnoc]
    have h1 : L.sumAcc ((na + 1) + Nb + 4) rNs = S + Nb + 4 := by
      rw [L.sumAcc_add ((na + 1) + Nb) 4 rNs, L.sumAcc_add (na + 1) Nb rNs, ← hS_def]
    have h2 : L.sumAcc ((na + 1) + Nb + 2) rNs = S + Nb + 2 := by
      rw [L.sumAcc_add ((na + 1) + Nb) 2 rNs, L.sumAcc_add (na + 1) Nb rNs, ← hS_def]
    let hcB := L.cChainOk_le ((na + 1) + Nb + 4) (na + 1) (by omega) rNs
    let hcA := L.cChainOk_le ((na + 1) + Nb + 2) (na + 1) (by omega) rNs
    have hmid_core :
        L.comp (L.c (cr := cr) (β := β) (S + Nb) (S + Nb + 1) (by omega))
          (L.comp (L.c (S + Nb + 2) S (by omega))
            (L.castLeft h1 (L.cChainAt ((na + 1) + Nb + 4) (na + 1) rNs hcB))) =
        L.castRight (by omega : L.sumAcc ((na + 1) + Nb + 2) rNs + L.twoMul rNs.length + 2 =
            L.sumAcc ((na + 1) + Nb + 4) rNs + L.twoMul rNs.length)
          (L.comp (L.c (S + Nb) S (by omega))
            (L.comp (L.castLeft h2 (L.cChainAt ((na + 1) + Nb + 2) (na + 1) rNs hcA))
              (L.c (L.sumAcc ((na + 1) + Nb + 2) rNs + L.twoMul rNs.length) ((Nb + 0 + 3) + S_map) (by omega)))) := by
      rw [← L.comp_assoc (L.c (S + Nb) (S + Nb + 1) _)]
      have hsw_c : L.comp (L.c (cr := cr) (β := β) (S + Nb) (S + Nb + 1) (by omega))
          (L.c (S + Nb + 2) S (by omega)) =
          L.comp (L.c (S + Nb) S (by omega)) (L.c (S + Nb + 2) (S + Nb + 3) (by omega)) := by
        simpa using hswap
      rw [hsw_c, L.comp_assoc (L.c (S + Nb) S _), ← L.comp_castRight]
      congr 1; congr 1
      have hsub2 : ∀ (M : Nat) (hM : M = L.sumAcc ((na + 1) + Nb + 2) rNs)
          (h1' : L.sumAcc ((na + 1) + Nb + 4) rNs = M + 2)
          (h2' : L.sumAcc ((na + 1) + Nb + 2) rNs = M),
          L.comp (L.c (cr := cr) (β := β) M (M + 1) (by omega))
            (L.castLeft h1' (L.cChainAt ((na + 1) + Nb + 4) (na + 1) rNs hcB)) =
          L.castRight (by omega : L.sumAcc ((na + 1) + Nb + 2) rNs + L.twoMul rNs.length + 2 =
              L.sumAcc ((na + 1) + Nb + 4) rNs + L.twoMul rNs.length)
            (L.comp (L.castLeft h2' (L.cChainAt ((na + 1) + Nb + 2) (na + 1) rNs hcA))
              (L.c (L.sumAcc ((na + 1) + Nb + 2) rNs + L.twoMul rNs.length) ((Nb + 0 + 3) + S_map) (by omega))) := by
        intro M hM h1' h2'; subst hM
        rw [L.castLeft_rfl]
        have hc := L.c_last_comp_cChainAt (cr := cr) (β := β) ((na + 1) + Nb + 2) ((na + 1) + Nb + 4)
          (na + 1) (by omega) (by omega) rNs hcA hcB (heq := h1')
        rw [hc]
        congr 1; congr 1
        exact L.c_idx_congr (by omega) _ _
      exact hsub2 (S + Nb + 2) h2.symm h1 h2
    have h_sum_end : S_map + (Nb + L.twoMul 2) = L.sumAcc ((na + 1) + Nb + 4) rNs + L.twoMul rNs.length := by
      rw [hSmap_eq, L.sumAcc_add ((na + 1) + Nb) 4 rNs, L.sumAcc_add (na + 1) Nb rNs, ← hS_def]
      dsimp [L.twoMul]; omega
    have h_app_end : L.sumAcc 0 (((na + 1) :: rNs.map (· + 2)) ++ [Nb + L.twoMul 2]) =
        L.sumAcc ((na + 1) + Nb + 4) rNs + L.twoMul rNs.length := by
      rw [L.sumAcc_append]
      change S_map + (Nb + L.twoMul 2) = _
      exact h_sum_end
    have h_app_end2 : L.sumAcc 0 (((na + 1) :: rNs.map (· + 2)) ++ [Nb + L.twoMul 2]) =
        L.sumAcc ((na + 1) + Nb + 2) rNs + L.twoMul rNs.length + 2 := by
      rw [h_app_end, L.sumAcc_add ((na + 1) + Nb + 2) 2 rNs]; omega
    have h_map_end : L.sumAcc 0 ((na + 1) :: (rNs ++ [Nb + 2]).map (· + 2)) =
        L.sumAcc ((na + 1) + Nb + 4) rNs + L.twoMul rNs.length := by
      rw [List.map_append]; exact h_app_end
    have hRHS_strip :
        HEq (L.comp d1
              (L.castRight (by rw [L.sumAcc_append]; dsimp [L.sumAcc, L.twoMul]; change S_map + (Nb + 0 + 2) + 2 = S_map + (Nb + (0 + 2 + 2)); omega :
                  S_map + (Nb + L.twoMul 0 + 2) + 2 = L.sumAcc 0 (((na + 1) :: rNs.map (· + 2)) ++ [Nb + L.twoMul 2]))
                (L.c (S_map + (Nb + L.twoMul 0 + 2)) ((Nb + 0 + 3) + S_map) (by omega))))
          (L.comp d (L.castRight (by omega : L.sumAcc ((na + 1) + Nb + 2) rNs + L.twoMul rNs.length + 2 =
              L.sumAcc ((na + 1) + Nb + 4) rNs + L.twoMul rNs.length)
            (L.comp (L.c (S + Nb) S (by omega))
              (L.comp (L.castLeft h2 (L.cChainAt ((na + 1) + Nb + 2) (na + 1) rNs hcA))
                (L.c (L.sumAcc ((na + 1) + Nb + 2) rNs + L.twoMul rNs.length) ((Nb + 0 + 3) + S_map) (by omega)))))) := by
      dsimp only [d1]
      rw [L.comp_assoc d]
      refine L.comp_heq rfl rfl h_app_end _ _ _
        (L.castRight (by omega : L.sumAcc ((na + 1) + Nb + 2) rNs + L.twoMul rNs.length + 2 =
            L.sumAcc ((na + 1) + Nb + 4) rNs + L.twoMul rNs.length)
          (L.comp (L.c (S + Nb) S (by omega))
            (L.comp (L.castLeft h2 (L.cChainAt ((na + 1) + Nb + 2) (na + 1) rNs hcA))
              (L.c (L.sumAcc ((na + 1) + Nb + 2) rNs + L.twoMul rNs.length) ((Nb + 0 + 3) + S_map) (by omega)))))
        HEq.rfl ?_
      refine HEq.trans (L.comp_heq rfl hd1_eq.symm h_app_end2 _ _ _
          (L.c (L.sumAcc ((na + 1) + Nb + 2) rNs + L.twoMul rNs.length) ((Nb + 0 + 3) + S_map) (by omega))
          (L.castRight_heq _ _) (HEq.trans (L.castRight_heq _ _) (L.c_heq (j := (Nb + 0 + 3) + S_map) hd1_eq.symm _ _))) ?_
      rw [L.comp_assoc (L.c (S + Nb) S _)]
      exact (L.castRight_heq _ _).symm
    apply eq_of_heq
    refine HEq.trans ?_ (HEq.trans (heq_of_eq (congrArg (L.comp d) hmid_core)) hRHS_strip.symm)
    refine HEq.trans (L.castRight_heq _ _) ?_
    rw [L.comp_assoc d]
    refine L.comp_heq rfl rfl h_map_end _ _ _ _ HEq.rfl ?_
    refine L.comp_heq rfl (by rw [L.sumAcc_append]; change S + (Nb + 2) = _; omega) h_map_end _ _ _ _
      (L.castRight_heq _ _) ?_
    refine HEq.trans (L.castLeft_heq _ _) (HEq.trans (L.castRight_heq _ _)
      (HEq.trans (L.castLeft_heq _ _) (HEq.trans (L.castRight_heq _ _) ?_)))
    have hc_idx : L.c (cr := cr) (β := β) (L.sumAcc (na + 1) rNs + (Nb + 2)) ((na + 1) + L.sumAcc 0 rNs) (by
        have := L.sumAcc_add 0 (na + 1) rNs; rw [Nat.zero_add] at this; omega) =
        L.c (L.sumAcc (na + 1) rNs + (Nb + 2)) S (by omega) := by
      exact L.c_idx_congr (by have := L.sumAcc_add 0 (na + 1) rNs; rw [Nat.zero_add] at this; rw [hS_def, this]; omega) _ _
    refine L.comp_heq (by rw [← hS_def]; omega) (by rw [← hS_def]; omega)
        (by rw [L.sumAcc_add ((na + 1) + (Nb + 2)) 2 rNs, L.sumAcc_add (na + 1) (Nb + 2) rNs, L.sumAcc_add ((na + 1) + Nb) 4 rNs, L.sumAcc_add (na + 1) Nb rNs]; omega)
        (L.c (L.sumAcc (na + 1) rNs + (Nb + 2)) ((na + 1) + L.sumAcc 0 rNs) (by
          have := L.sumAcc_add 0 (na + 1) rNs; rw [Nat.zero_add] at this; omega))
        (L.c (S + Nb + 2) S (by omega)) _ (L.castLeft h1 (L.cChainAt ((na + 1) + Nb + 4) (na + 1) rNs hcB)) ?_ ?_
    · rw [hc_idx]; exact L.c_heq (by rw [← hS_def]; omega) _ _
    · exact HEq.trans (L.castLeft_heq _ _) (HEq.trans (L.cChainAt_heq (by omega) rNs _ hcB) (L.castLeft_heq _ _).symm)
  rw [hdiag_mid]
  rw [mFold_snoc_c_cdag0Pow_1 (F :: rest) B hNs' hNb d1 (F.act (L.om (na + 1)) u₁, rVec.mapCdags0) uB]
  -- Simplify B.act (cdag (Nb + 0) 1 ∘ cdag0Pow Nb 0) uB = B.act (cdag (Nb + L.twoMul 0) 1) uB
  have hB1 : B.act (L.comp (L.cdag (Nb + L.twoMul 0) (0 + 1) (by omega)) (L.cdag0Pow Nb 0)) uB =
      B.act (L.cdag (Nb + L.twoMul 0) 1 (by omega)) uB := by
    dsimp [L.cdag0Pow]; rw [L.comp_id]
  rw [hB1]
  have hm_d := mFold_snoc_rel_d (F :: rest) B hNs' (adm_add_twoMul B hNb 0) (B.adm_add2 (adm_add_twoMul B hNb 0)) 1
    (by omega) (by omega) d1 (F.act (L.om (na + 1)) u₁, rVec.mapCdags0) uB
  rw [← hm_d]
  -- Simplify LHS diagram using cChainAt_comp_cdag_gen
  have hLHS_cdag : L.comp d1 (L.castLeft (by omega : S_map + (Nb + L.twoMul 0) + 2 = S_map + (Nb + L.twoMul 0 + 2))
      (L.castRight (by rw [L.sumAcc_append] : S_map + (Nb + L.twoMul 0) = L.sumAcc 0 (((na + 1) :: rNs.map (· + 2)) ++ [Nb + L.twoMul 0]))
        (L.cdag (S_map + (Nb + L.twoMul 0)) (1 + S_map) (by omega)))) =
      L.comp d (L.castRight (by rw [L.sumAcc_append]; change S + Nb + L.twoMul rNs.length = S_map + (Nb + L.twoMul 0); rw [hSmap_eq]; dsimp [L.twoMul]; omega :
          S + Nb + L.twoMul rNs.length = L.sumAcc 0 (((na + 1) :: rNs.map (· + 2)) ++ [Nb + L.twoMul 0]))
        (L.castLeft (by rw [L.sumAcc_add, ← hS_def])
          (L.castRight (by rw [L.sumAcc_add, ← hS_def])
            (L.cChainAt ((na + 1) + Nb) (na + 1) rNs (L.cChainOk_le ((na + 1) + Nb) (na + 1) (by omega) rNs))))) := by
    dsimp only [d1]
    rw [L.comp_assoc d, L.comp_castMiddle, L.comp_assoc (L.c (S + Nb) S _)]
    have hgen := cChainAt_comp_cdag_gen (cr := cr) (β := β) (na + 1) ((na + 1) + Nb + 2) Nb
      rfl (by omega) rNs (L.cChainOk_le ((na + 1) + Nb + 2) (na + 1) (by omega) rNs)
      (heq := by rw [L.sumAcc_add ((na + 1) + Nb) 2 rNs, L.sumAcc_add (na + 1) Nb rNs])
    have hsub_g : ∀ (S0 Q1 Q2 : Nat) (hS0 : S0 = L.sumAcc (na + 1) rNs)
        (hQ1 : Q1 = S_map + (Nb + L.twoMul 0))
        (hQ2 : Q2 = L.sumAcc (na + 1) rNs + Nb + L.twoMul rNs.length) (hQQ : Q1 = Q2)
        (hL0 : L.sumAcc ((na + 1) + Nb + 2) rNs = S0 + Nb + 2)
        (hL1 : Q1 + 2 = L.sumAcc ((na + 1) + Nb + 2) rNs + L.twoMul rNs.length)
        (hR1 : Q1 = L.sumAcc 0 (((na + 1) :: rNs.map (· + 2)) ++ [Nb + L.twoMul 0]))
        (hR2 : S0 + Nb + L.twoMul rNs.length = L.sumAcc 0 (((na + 1) :: rNs.map (· + 2)) ++ [Nb + L.twoMul 0]))
        (hR3 : L.sumAcc ((na + 1) + Nb) rNs = S0 + Nb)
        (hR4 : L.sumAcc ((na + 1) + Nb) rNs + L.twoMul rNs.length = S0 + Nb + L.twoMul rNs.length),
        L.castRight hR1 (L.comp (L.c (cr := cr) (β := β) (S0 + Nb) S0 (by have := L.le_sumAcc (na + 1) rNs; omega))
          (L.comp (L.castLeft hL0
              (L.cChainAt ((na + 1) + Nb + 2) (na + 1) rNs (L.cChainOk_le ((na + 1) + Nb + 2) (na + 1) (by omega) rNs)))
            (L.castLeft hL1 (L.cdag Q1 (1 + S_map) (by omega))))) =
        L.castRight hR2
          (L.castLeft hR3
            (L.castRight hR4
              (L.cChainAt ((na + 1) + Nb) (na + 1) rNs (L.cChainOk_le ((na + 1) + Nb) (na + 1) (by omega) rNs)))) := by
      intro S0 Q1 Q2 hS0 hQ1 hQ2 hQQ hL0 hL1 hR1 hR2 hR3 hR4
      subst hS0; subst hQ2; subst hQQ
      have hcd_idx : 1 + S_map = L.sumAcc (na + 1) rNs + L.twoMul rNs.length + 1 := by
        rw [hSmap_eq, hS_def]; omega
      rw [L.cdag_idx_congr hcd_idx (by omega) (by have := L.le_sumAcc (na + 1) rNs; omega)]
      rw [hgen]
    have hqq : S_map + (Nb + L.twoMul 0) = L.sumAcc (na + 1) rNs + Nb + L.twoMul rNs.length := by
      rw [hSmap_eq, hS_def]; dsimp [L.twoMul]; omega
    have hcc2 := hsub_g S (S_map + (Nb + L.twoMul 0)) (L.sumAcc (na + 1) rNs + Nb + L.twoMul rNs.length)
      hS_def rfl rfl hqq
      (by rw [L.sumAcc_add ((na + 1) + Nb) 2 rNs, L.sumAcc_add (na + 1) Nb rNs, ← hS_def])
      (by rw [hqq, L.sumAcc_add ((na + 1) + Nb) 2 rNs, L.sumAcc_add (na + 1) Nb rNs]; omega)
      (by rw [L.sumAcc_append])
      (by rw [hS_def, ← hqq, L.sumAcc_append])
      (by rw [L.sumAcc_add (na + 1) Nb rNs, ← hS_def])
      (by rw [L.sumAcc_add (na + 1) Nb rNs, ← hS_def])
    apply congrArg (L.comp d)
    apply eq_of_heq
    refine HEq.trans ?_ (HEq.trans (L.castRight_heq _ _).symm (heq_of_eq hcc2))
    refine L.comp_heq rfl rfl (by rw [L.sumAcc_append]) _ _ _ _ HEq.rfl ?_
    refine L.comp_heq rfl rfl (by rw [L.sumAcc_append]) _ _ _ _ HEq.rfl ?_
    exact HEq.trans (L.castLeft_heq _ _) (HEq.trans (L.castLeft_heq _ _) (HEq.trans (L.castRight_heq _ _) (L.castLeft_heq _ _).symm))
  rw [hLHS_cdag]
  -- Now simplify RHS using cChainWord and rhoWord_cChainWord
  have hRHS_sub :
      (snocPullDiag (F :: rest) B hNb hNs' d (F.act (L.om (na + 1)) u₁, rVec.mapCdags0) uB).toFun
        (L.castLeft (by dsimp [L.sumAcc]; rw [Nat.zero_add])
          (L.castRight (by rw [← hS_def, ← hSmap_eq])
            (L.cChainAt (na + 1) (na + 1) rNs (L.cChainOk_le (na + 1) (na + 1) (by omega) rNs)))) =
      mFoldOf ((F :: rest) ++ [B])
        ⟨((na + 1) :: rNs.map (· + 2)) ++ [Nb + L.twoMul 0],
          mFoldAdm_snoc hNs' (adm_add_twoMul B hNb 0),
          L.comp d (L.castRight (by rw [L.sumAcc_append]; change S + Nb + L.twoMul rNs.length = S_map + (Nb + L.twoMul 0); rw [hSmap_eq]; dsimp [L.twoMul]; omega :
              S + Nb + L.twoMul rNs.length = L.sumAcc 0 (((na + 1) :: rNs.map (· + 2)) ++ [Nb + L.twoMul 0]))
            (L.castLeft (by rw [L.sumAcc_add (na + 1) Nb rNs, ← hS_def] :
                L.sumAcc ((na + 1) + Nb) rNs = S + Nb)
              (L.castRight (by rw [L.sumAcc_add (na + 1) Nb rNs, ← hS_def] :
                  L.sumAcc ((na + 1) + Nb) rNs + L.twoMul rNs.length = S + Nb + L.twoMul rNs.length)
                (L.cChainAt ((na + 1) + Nb) (na + 1) rNs (L.cChainOk_le ((na + 1) + Nb) (na + 1) (by omega) rNs))))),
          MFamVec.snoc (fs := F :: rest) (F.act (L.om (na + 1)) u₁, rVec.mapCdags0) uB⟩ := by
    let hc := L.cChainOk_le (na + 1) (na + 1) (by omega) rNs
    rw [← ofWord_cChainWord (na + 1) (na + 1) rNs hc]
    let hL0 : L.sumAcc (na + 1) rNs = L.sumAcc 0 ((na + 1) :: rNs) := by
      dsimp [L.sumAcc]; rw [Nat.zero_add]
    let wc : Word (L.sumAcc 0 ((na + 1) :: rNs)) (L.sumAcc (na + 1) rNs + L.twoMul rNs.length) :=
      @Eq.rec Nat (L.sumAcc (na + 1) rNs) (fun X _ => Word X (L.sumAcc (na + 1) rNs + L.twoMul rNs.length))
        (cChainWord (na + 1) (na + 1) rNs hc) _ hL0
    have hpull_cast : ∀ (K1 K2 : Nat) (hK1 : K1 = L.sumAcc (na + 1) rNs)
        (hKK : K1 = K2)
        (w : Word K2 (K1 + L.twoMul rNs.length))
        (hw_eq : w = @Eq.rec Nat K1 (fun X _ => Word X (K1 + L.twoMul rNs.length)) (hK1 ▸ cChainWord (na + 1) (na + 1) rNs hc) K2 hKK)
        (hR' : K1 + L.twoMul rNs.length = L.sumAcc 0 ((na + 1) :: rNs.map (· + 2))),
        L.castLeft hKK (L.castRight hR' (L.ofWord (hK1 ▸ cChainWord (na + 1) (na + 1) rNs hc))) =
        L.castRight (cr := cr) (β := β) hR' (L.ofWord w) := by
      intro K1 K2 hK1 hKK w hw_eq hR'; subst hKK; subst hw_eq; rfl
    rw [hpull_cast (L.sumAcc (na + 1) rNs) (L.sumAcc 0 ((na + 1) :: rNs)) rfl hL0 wc rfl (by rw [← hS_def, ← hSmap_eq])]
    rw [snocPullDiag_castRight_word]
    have hr := rWord_cChainWord (na + 1) (na + 1) (by omega) rNs hc
    have hrho := rhoWord_cChainWord (cr := cr) (β := β) (na + 1) (na + 1) Nb (by omega) rNs hc
      (L.cChainOk_le ((na + 1) + Nb) (na + 1) (by omega) rNs)
    have hr_cast : ∀ {A A' B : Nat} (h : A = A') (w0 : Word A B),
        rWord (@Eq.rec Nat A (fun X _ => Word X B) w0 A' h) = rWord w0 := by
      intro _ _ _ h w0; subst h; rfl
    have hrho_cast : ∀ {A A' B : Nat} (h : A = A') (w0 : Word A B) (Nt : Nat),
        HEq (rhoWord (cr := cr) (β := β) (@Eq.rec Nat A (fun X _ => Word X B) w0 A' h) Nt)
            (rhoWord (cr := cr) (β := β) w0 Nt) := by
      intro _ _ _ h w0 _; subst h; rfl
    have hrw : rWord wc = 0 := by dsimp only [wc]; rw [hr_cast hL0]; exact hr
    have hmn := mFoldOf_snoc_castNb (F :: rest) B (by rw [hrw]) hNs'
      (adm_add_twoMul B hNb (rWord wc)) (adm_add_twoMul B hNb 0)
      (L.comp d (L.castRight (by
          rw [L.sumAcc_append, show ∀ a b, L.sumAcc a [b] = a + b from fun _ _ => rfl]
          change L.sumAcc (na + 1) rNs + L.twoMul rNs.length + Nb + L.twoMul (rWord wc) = S_map + (Nb + L.twoMul (rWord wc))
          rw [hSmap_eq, hS_def]; omega) (rhoWord wc Nb)))
      (F.act (L.om (na + 1)) u₁, rVec.mapCdags0)
      (B.act (L.cdag0Pow Nb (rWord wc)) uB)
    rw [hmn, cdag0Pow_cast_eq B hrw (by rw [hrw]) uB]
    dsimp [L.cdag0Pow]; rw [B.act_id]
    congr 1; congr 1
    apply eq_of_heq
    refine HEq.trans (L.castRight_heq _ _) ?_
    refine L.comp_heq rfl rfl (by rw [hrw]; dsimp [L.sumAcc]) _ _ _ _ HEq.rfl ?_
    refine HEq.trans (L.castRight_heq _ _) (HEq.trans (hrho_cast hL0 (cChainWord (na + 1) (na + 1) rNs hc) Nb) (HEq.trans (by rw [hrho]) ?_))
    refine HEq.trans (L.castLeft_heq _ _) (HEq.trans (L.castRight_heq _ _) ?_)
    exact (HEq.trans (L.castRight_heq _ _) (HEq.trans (L.castLeft_heq _ _) (L.castRight_heq _ _))).symm
  exact hRHS_sub.symm

theorem snocPullDiag_add_uB (fs : List (Family cr β)) (B : Family cr β)
    {N N'A Nb : Nat} (hNb : B.adm Nb) {Ns : List Nat} (hNs : mFoldAdm fs Ns)
    (d : L cr β N (N'A + Nb)) (vec : MFamVec fs Ns) (u₁ u₂ : B.Obj Nb)
    (dA : L cr β N'A (L.sumAcc 0 Ns)) :
    (snocPullDiag fs B hNb hNs d vec ((B.rmod Nb).add u₁ u₂)).toFun dA =
    QuotMod.rmod.add ((snocPullDiag fs B hNb hNs d vec u₁).toFun dA)
      ((snocPullDiag fs B hNb hNs d vec u₂).toFun dA) :=
  QuotMod.ext_of _
    (φ := snocPullDiag fs B hNb hNs d vec ((B.rmod Nb).add u₁ u₂))
    (ψ := {
      toFun := fun x => QuotMod.rmod.add ((snocPullDiag fs B hNb hNs d vec u₁).toFun x)
        ((snocPullDiag fs B hNb hNs d vec u₂).toFun x)
      map_add := fun x y => by
        rw [(snocPullDiag fs B hNb hNs d vec u₁).map_add,
            (snocPullDiag fs B hNb hNs d vec u₂).map_add]
        rw [QuotMod.rmod.add_assoc, ← QuotMod.rmod.add_assoc ((snocPullDiag fs B hNb hNs d vec u₁).toFun y),
            QuotMod.rmod.add_comm ((snocPullDiag fs B hNb hNs d vec u₁).toFun y),
            QuotMod.rmod.add_assoc, ← QuotMod.rmod.add_assoc]
      map_smul := fun r x => by
        rw [(snocPullDiag fs B hNb hNs d vec u₁).map_smul,
            (snocPullDiag fs B hNb hNs d vec u₂).map_smul, QuotMod.rmod.smul_add] })
    (fun w => by
      change snocPullWord fs B hNb hNs d vec ((B.rmod Nb).add u₁ u₂) w =
        QuotMod.rmod.add (snocPullWord fs B hNb hNs d vec u₁ w) (snocPullWord fs B hNb hNs d vec u₂ w)
      dsimp only [snocPullWord, mFoldOf]
      rw [B.act_add_right]
      exact QuotMod.sound (MRel.lin_vec_add _ _ (MVecAdd.snoc_last vec _ _))) dA

theorem snocPullDiag_smul_uB (fs : List (Family cr β)) (B : Family cr β)
    {N N'A Nb : Nat} (hNb : B.adm Nb) {Ns : List Nat} (hNs : mFoldAdm fs Ns)
    (r : R) (d : L cr β N (N'A + Nb)) (vec : MFamVec fs Ns) (uB : B.Obj Nb)
    (dA : L cr β N'A (L.sumAcc 0 Ns)) :
    (snocPullDiag fs B hNb hNs d vec ((B.rmod Nb).smul r uB)).toFun dA =
    QuotMod.rmod.smul r ((snocPullDiag fs B hNb hNs d vec uB).toFun dA) :=
  QuotMod.ext_of _
    (φ := snocPullDiag fs B hNb hNs d vec ((B.rmod Nb).smul r uB))
    (ψ := {
      toFun := fun x => QuotMod.rmod.smul r ((snocPullDiag fs B hNb hNs d vec uB).toFun x)
      map_add := fun x y => by
        rw [(snocPullDiag fs B hNb hNs d vec uB).map_add, QuotMod.rmod.smul_add]
      map_smul := fun s x => by
        rw [(snocPullDiag fs B hNb hNs d vec uB).map_smul, ← QuotMod.rmod.mul_smul,
            cr.mul_comm, QuotMod.rmod.mul_smul] })
    (fun w => by
      change snocPullWord fs B hNb hNs d vec ((B.rmod Nb).smul r uB) w =
        QuotMod.rmod.smul r (snocPullWord fs B hNb hNs d vec uB w)
      dsimp only [snocPullWord, mFoldOf]
      rw [B.act_smul_right]
      exact QuotMod.sound (MRel.lin_vec_smul _ r _ (MVecSmul.snoc_last r vec _))) dA

theorem snocPullDiag_add_diag (fs : List (Family cr β)) (B : Family cr β)
    {N N'A Nb : Nat} (hNb : B.adm Nb) {Ns : List Nat} (hNs : mFoldAdm fs Ns)
    (d1 d2 : L cr β N (N'A + Nb)) (vec : MFamVec fs Ns) (uB : B.Obj Nb)
    (dA : L cr β N'A (L.sumAcc 0 Ns)) :
    (snocPullDiag fs B hNb hNs ((L.rmod N (N'A + Nb)).add d1 d2) vec uB).toFun dA =
    QuotMod.rmod.add ((snocPullDiag fs B hNb hNs d1 vec uB).toFun dA)
      ((snocPullDiag fs B hNb hNs d2 vec uB).toFun dA) :=
  QuotMod.ext_of _
    (φ := snocPullDiag fs B hNb hNs ((L.rmod N (N'A + Nb)).add d1 d2) vec uB)
    (ψ := {
      toFun := fun x => QuotMod.rmod.add ((snocPullDiag fs B hNb hNs d1 vec uB).toFun x)
        ((snocPullDiag fs B hNb hNs d2 vec uB).toFun x)
      map_add := fun x y => by
        rw [(snocPullDiag fs B hNb hNs d1 vec uB).map_add,
            (snocPullDiag fs B hNb hNs d2 vec uB).map_add]
        rw [QuotMod.rmod.add_assoc, ← QuotMod.rmod.add_assoc ((snocPullDiag fs B hNb hNs d1 vec uB).toFun y),
            QuotMod.rmod.add_comm ((snocPullDiag fs B hNb hNs d1 vec uB).toFun y),
            QuotMod.rmod.add_assoc, ← QuotMod.rmod.add_assoc]
      map_smul := fun r x => by
        rw [(snocPullDiag fs B hNb hNs d1 vec uB).map_smul,
            (snocPullDiag fs B hNb hNs d2 vec uB).map_smul, QuotMod.rmod.smul_add] })
    (fun w => by
      change snocPullWord fs B hNb hNs ((L.rmod N (N'A + Nb)).add d1 d2) vec uB w =
        QuotMod.rmod.add (snocPullWord fs B hNb hNs d1 vec uB w) (snocPullWord fs B hNb hNs d2 vec uB w)
      dsimp only [snocPullWord, mFoldOf]
      rw [L.comp_add_left]
      exact QuotMod.sound (MRel.lin_diag_add _ _ _ _)) dA

theorem snocPullDiag_smul_diag (fs : List (Family cr β)) (B : Family cr β)
    {N N'A Nb : Nat} (hNb : B.adm Nb) {Ns : List Nat} (hNs : mFoldAdm fs Ns)
    (r : R) (d1 : L cr β N (N'A + Nb)) (vec : MFamVec fs Ns) (uB : B.Obj Nb)
    (dA : L cr β N'A (L.sumAcc 0 Ns)) :
    (snocPullDiag fs B hNb hNs ((L.rmod N (N'A + Nb)).smul r d1) vec uB).toFun dA =
    QuotMod.rmod.smul r ((snocPullDiag fs B hNb hNs d1 vec uB).toFun dA) :=
  QuotMod.ext_of _
    (φ := snocPullDiag fs B hNb hNs ((L.rmod N (N'A + Nb)).smul r d1) vec uB)
    (ψ := {
      toFun := fun x => QuotMod.rmod.smul r ((snocPullDiag fs B hNb hNs d1 vec uB).toFun x)
      map_add := fun x y => by
        rw [(snocPullDiag fs B hNb hNs d1 vec uB).map_add, QuotMod.rmod.smul_add]
      map_smul := fun s x => by
        rw [(snocPullDiag fs B hNb hNs d1 vec uB).map_smul, ← QuotMod.rmod.mul_smul,
            cr.mul_comm, QuotMod.rmod.mul_smul] })
    (fun w => by
      change snocPullWord fs B hNb hNs ((L.rmod N (N'A + Nb)).smul r d1) vec uB w =
        QuotMod.rmod.smul r (snocPullWord fs B hNb hNs d1 vec uB w)
      dsimp only [snocPullWord, mFoldOf]
      rw [L.comp_smul_left]
      exact QuotMod.sound (MRel.lin_diag_smul _ r _ _)) dA

theorem snocPullDiag_comp_word (fs : List (Family cr β)) (B : Family cr β)
    {N N'A M Nb : Nat} (hNb : B.adm Nb) {Ns : List Nat} (hNs : mFoldAdm fs Ns)
    (d : L cr β N (N'A + Nb)) (vec : MFamVec fs Ns) (uB : B.Obj Nb)
    (w₁ : Word N'A M) (d₂ : L cr β M (L.sumAcc 0 Ns)) :
    (snocPullDiag fs B hNb hNs d vec uB).toFun (L.comp (L.ofWord w₁) d₂) =
    (snocPullDiag fs B (adm_add_twoMul B hNb (rWord w₁)) hNs
      (L.comp d (L.castRight (by omega :
        M + Nb + L.twoMul (rWord w₁) = M + (Nb + L.twoMul (rWord w₁))) (rhoWord w₁ Nb)))
      vec (B.act (L.cdag0Pow Nb (rWord w₁)) uB)).toFun d₂ :=
  QuotMod.ext_of _
    (φ := {
      toFun := fun x => (snocPullDiag fs B hNb hNs d vec uB).toFun (L.comp (L.ofWord w₁) x)
      map_add := fun x y => by rw [L.comp_add_right, (snocPullDiag fs B hNb hNs d vec uB).map_add]
      map_smul := fun r x => by rw [L.comp_smul_right, (snocPullDiag fs B hNb hNs d vec uB).map_smul] })
    (ψ := snocPullDiag fs B (adm_add_twoMul B hNb (rWord w₁)) hNs
      (L.comp d (L.castRight (by omega) (rhoWord w₁ Nb)))
      vec (B.act (L.cdag0Pow Nb (rWord w₁)) uB))
    (fun w₂ => by
      change (snocPullDiag fs B hNb hNs d vec uB).toFun (L.comp (L.ofWord w₁) (L.ofWord w₂)) =
        snocPullWord fs B (adm_add_twoMul B hNb (rWord w₁)) hNs
          (L.comp d (L.castRight (by omega) (rhoWord w₁ Nb)))
          vec (B.act (L.cdag0Pow Nb (rWord w₁)) uB) w₂
      rw [L.comp_ofWord, snocPullDiag_ofWord, snocPullWord_append]) d₂

theorem snocPullDiag_rel_c_left (F : Family cr β) (rest : List (Family cr β)) (B : Family cr β)
    {N N'A na Nb : Nat} (hNb : B.adm Nb) {rNs : List Nat}
    (hNs : mFoldAdm (F :: rest) ((na + 1) :: rNs))
    (hNs' : mFoldAdm (F :: rest) ((na + 1) :: rNs.map (· + 2)))
    (d : L cr β N (N'A + Nb)) (d₁ : L cr β N'A (L.sumAcc 0 ((na + 1) :: rNs)))
    (u₁ : F.Obj (na + 1)) (rVec : MFamVec rest rNs) (uB : B.Obj Nb) :
    (snocPullDiag (F :: rest) B hNb hNs d (u₁, rVec) uB).toFun
      (L.comp d₁ (L.om (L.sumAcc 0 ((na + 1) :: rNs)))) =
    (snocPullDiag (F :: rest) B hNb hNs' d (F.act (L.om (na + 1)) u₁, rVec.mapCdags0) uB).toFun
      (L.comp d₁ (L.castLeft (by simp [L.sumAcc] : L.sumAcc (na + 1) rNs = L.sumAcc 0 ((na + 1) :: rNs))
        (L.castRight (by
            rw [show L.sumAcc 0 ((na + 1) :: rNs.map (· + 2)) = L.sumAcc (na + 1) (rNs.map (· + 2)) by simp [L.sumAcc]]
            rw [sumAcc_map_add2] :
            L.sumAcc (na + 1) rNs + L.twoMul rNs.length =
            L.sumAcc 0 ((na + 1) :: rNs.map (· + 2)))
          (L.cChainAt (na + 1) (na + 1) rNs (L.cChainOk_le (na + 1) (na + 1) (by omega) rNs))))) :=
  QuotMod.ext_of _
    (φ := {
      toFun := fun x => (snocPullDiag (F :: rest) B hNb hNs d (u₁, rVec) uB).toFun
        (L.comp x (L.om (L.sumAcc 0 ((na + 1) :: rNs))))
      map_add := fun x y => by rw [L.comp_add_left, (snocPullDiag _ B hNb hNs d _ uB).map_add]
      map_smul := fun r x => by rw [L.comp_smul_left, (snocPullDiag _ B hNb hNs d _ uB).map_smul] })
    (ψ := {
      toFun := fun x => (snocPullDiag (F :: rest) B hNb hNs' d (F.act (L.om (na + 1)) u₁, rVec.mapCdags0) uB).toFun
        (L.comp x (L.castLeft (by simp [L.sumAcc]) (L.castRight (by
            rw [show L.sumAcc 0 ((na + 1) :: rNs.map (· + 2)) = L.sumAcc (na + 1) (rNs.map (· + 2)) by simp [L.sumAcc]]
            rw [sumAcc_map_add2])
          (L.cChainAt (na + 1) (na + 1) rNs (L.cChainOk_le (na + 1) (na + 1) (by omega) rNs)))))
      map_add := fun x y => by rw [L.comp_add_left, (snocPullDiag _ B hNb hNs' d _ uB).map_add]
      map_smul := fun r x => by rw [L.comp_smul_left, (snocPullDiag _ B hNb hNs' d _ uB).map_smul] })
    (fun w₁ => by
      dsimp only
      rw [snocPullDiag_comp_word, snocPullDiag_comp_word]
      exact snocPullDiag_rel_c_nil F rest B (adm_add_twoMul B hNb (rWord w₁)) hNs hNs'
        (L.comp d (L.castRight (by omega) (rhoWord w₁ Nb)))
        u₁ rVec (B.act (L.cdag0Pow Nb (rWord w₁)) uB)) d₁

def snocPullM (fs : List (Family cr β)) (B : Family cr β)
    {N N'A Nb : Nat} (hNb : B.adm Nb)
    (d : L cr β N (N'A + Nb)) (uB : B.Obj Nb) :
    RLinMap ((mFoldFusion fs).rmod N'A) ((mFoldFusion (fs ++ [B])).rmod N) :=
  QuotMod.lift QuotMod.rmod
    (fun g : MGen fs N'A => (snocPullDiag fs B hNb g.hNs d g.vec uB).toFun g.diag)
    (by
      intro x y hrel
      cases hrel with
      | lin_diag_add hNs d1 d2 vec =>
        exact (snocPullDiag fs B hNb hNs d vec uB).map_add d1 d2
      | lin_diag_smul hNs r d1 vec =>
        exact (snocPullDiag fs B hNb hNs d vec uB).map_smul r d1
      | lin_vec_add hNs d1 hadd =>
        exact snocPullDiag_add_vec fs B hNb hNs d hadd uB d1
      | lin_vec_smul hNs r d1 hsmul =>
        exact snocPullDiag_smul_vec fs B hNb hNs r d hsmul uB d1
      | rel_a hNs₁ j hc d1 =>
        exact snocPullDiag_c_left fs B hNb hNs₁ d j hc uB d1
      | rel_b hNs₁ j hc d1 =>
        exact snocPullDiag_cdag_left fs B hNb hNs₁ d j hc uB d1
      | rel_c hNs hNs' d1 u₁ rVec =>
        exact snocPullDiag_rel_c_left _ _ B hNb hNs hNs' d d1 u₁ rVec uB)

theorem snocPullM_of (fs : List (Family cr β)) (B : Family cr β)
    {N N'A Nb : Nat} (hNb : B.adm Nb)
    (d : L cr β N (N'A + Nb)) (uB : B.Obj Nb) (g : MGen fs N'A) :
    (snocPullM fs B hNb d uB).toFun (mFoldOf fs g) =
    (snocPullDiag fs B hNb g.hNs d g.vec uB).toFun g.diag := rfl

theorem snocPullM_comp_left (fs : List (Family cr β)) (B : Family cr β)
    {M N N'A Nb : Nat} (hNb : B.adm Nb)
    (d_left : L cr β M N) (d1 : L cr β N (N'A + Nb)) (uB : B.Obj Nb) (mA : MObj fs N'A) :
    (snocPullM fs B hNb (L.comp d_left d1) uB).toFun mA =
    (mFoldFusion (fs ++ [B])).act d_left ((snocPullM fs B hNb d1 uB).toFun mA) :=
  QuotMod.ext_of _
    (φ := snocPullM fs B hNb (L.comp d_left d1) uB)
    (ψ := RLinMap.comp ((mFoldFusion (fs ++ [B])).actLin d_left) (snocPullM fs B hNb d1 uB))
    (fun g => by
      change (snocPullDiag fs B hNb g.hNs (L.comp d_left d1) g.vec uB).toFun g.diag =
        (mFoldFusion (fs ++ [B])).act d_left ((snocPullDiag fs B hNb g.hNs d1 g.vec uB).toFun g.diag)
      exact snocPullDiag_comp_left fs B hNb g.hNs d_left d1 g.vec uB g.diag) mA

private theorem rmod_add_4_swap {R : Type} {cr : CRing R} {M : Type} (rm : RMod cr M)
    (a b c d : M) : rm.add (rm.add a b) (rm.add c d) = rm.add (rm.add a c) (rm.add b d) := by
  rw [rm.add_assoc, ← rm.add_assoc b, rm.add_comm b c, rm.add_assoc c, ← rm.add_assoc]

theorem snocPullM_add_diag (fs : List (Family cr β)) (B : Family cr β)
    {N N'A Nb : Nat} (hNb : B.adm Nb)
    (d1 d2 : L cr β N (N'A + Nb)) (uB : B.Obj Nb) (mA : MObj fs N'A) :
    (snocPullM fs B hNb ((L.rmod N (N'A + Nb)).add d1 d2) uB).toFun mA =
    QuotMod.rmod.add ((snocPullM fs B hNb d1 uB).toFun mA) ((snocPullM fs B hNb d2 uB).toFun mA) :=
  QuotMod.ext_of QuotMod.rmod
    (φ := snocPullM fs B hNb ((L.rmod N (N'A + Nb)).add d1 d2) uB)
    (ψ := {
      toFun := fun x => QuotMod.rmod.add ((snocPullM fs B hNb d1 uB).toFun x) ((snocPullM fs B hNb d2 uB).toFun x)
      map_add := fun x y => by
        have h1 : (snocPullM fs B hNb d1 uB).toFun (QuotMod.rmod.add x y) =
            QuotMod.rmod.add ((snocPullM fs B hNb d1 uB).toFun x) ((snocPullM fs B hNb d1 uB).toFun y) :=
          (snocPullM fs B hNb d1 uB).map_add x y
        have h2 : (snocPullM fs B hNb d2 uB).toFun (QuotMod.rmod.add x y) =
            QuotMod.rmod.add ((snocPullM fs B hNb d2 uB).toFun x) ((snocPullM fs B hNb d2 uB).toFun y) :=
          (snocPullM fs B hNb d2 uB).map_add x y
        rw [h1, h2]
        exact rmod_add_4_swap QuotMod.rmod _ _ _ _
      map_smul := fun r x => by
        have h1 : (snocPullM fs B hNb d1 uB).toFun (QuotMod.rmod.smul r x) =
            QuotMod.rmod.smul r ((snocPullM fs B hNb d1 uB).toFun x) :=
          (snocPullM fs B hNb d1 uB).map_smul r x
        have h2 : (snocPullM fs B hNb d2 uB).toFun (QuotMod.rmod.smul r x) =
            QuotMod.rmod.smul r ((snocPullM fs B hNb d2 uB).toFun x) :=
          (snocPullM fs B hNb d2 uB).map_smul r x
        rw [h1, h2]
        exact (QuotMod.rmod.smul_add r _ _).symm })
    (fun g => snocPullDiag_add_diag fs B hNb g.hNs d1 d2 g.vec uB g.diag) mA

theorem snocPullM_smul_diag (fs : List (Family cr β)) (B : Family cr β)
    {N N'A Nb : Nat} (hNb : B.adm Nb)
    (r : R) (d1 : L cr β N (N'A + Nb)) (uB : B.Obj Nb) (mA : MObj fs N'A) :
    (snocPullM fs B hNb ((L.rmod N (N'A + Nb)).smul r d1) uB).toFun mA =
    QuotMod.rmod.smul r ((snocPullM fs B hNb d1 uB).toFun mA) :=
  QuotMod.ext_of QuotMod.rmod
    (φ := snocPullM fs B hNb ((L.rmod N (N'A + Nb)).smul r d1) uB)
    (ψ := {
      toFun := fun x => QuotMod.rmod.smul r ((snocPullM fs B hNb d1 uB).toFun x)
      map_add := fun x y => by
        have h1 : (snocPullM fs B hNb d1 uB).toFun (QuotMod.rmod.add x y) =
            QuotMod.rmod.add ((snocPullM fs B hNb d1 uB).toFun x) ((snocPullM fs B hNb d1 uB).toFun y) :=
          (snocPullM fs B hNb d1 uB).map_add x y
        rw [h1]
        exact QuotMod.rmod.smul_add r _ _
      map_smul := fun s x => by
        have h1 : (snocPullM fs B hNb d1 uB).toFun (QuotMod.rmod.smul s x) =
            QuotMod.rmod.smul s ((snocPullM fs B hNb d1 uB).toFun x) :=
          (snocPullM fs B hNb d1 uB).map_smul s x
        rw [h1]
        exact Eq.trans (QuotMod.rmod.mul_smul r s _).symm
          (Eq.trans (congrArg (fun k => QuotMod.rmod.smul k _) (cr.mul_comm r s))
            (QuotMod.rmod.mul_smul s r _)) })
    (fun g => snocPullDiag_smul_diag fs B hNb g.hNs r d1 g.vec uB g.diag) mA

theorem snocPullM_add_uB (fs : List (Family cr β)) (B : Family cr β)
    {N N'A Nb : Nat} (hNb : B.adm Nb)
    (d1 : L cr β N (N'A + Nb)) (u₁ u₂ : B.Obj Nb) (mA : MObj fs N'A) :
    (snocPullM fs B hNb d1 ((B.rmod Nb).add u₁ u₂)).toFun mA =
    QuotMod.rmod.add ((snocPullM fs B hNb d1 u₁).toFun mA) ((snocPullM fs B hNb d1 u₂).toFun mA) :=
  QuotMod.ext_of QuotMod.rmod
    (φ := snocPullM fs B hNb d1 ((B.rmod Nb).add u₁ u₂))
    (ψ := {
      toFun := fun x => QuotMod.rmod.add ((snocPullM fs B hNb d1 u₁).toFun x) ((snocPullM fs B hNb d1 u₂).toFun x)
      map_add := fun x y => by
        have h1 : (snocPullM fs B hNb d1 u₁).toFun (QuotMod.rmod.add x y) =
            QuotMod.rmod.add ((snocPullM fs B hNb d1 u₁).toFun x) ((snocPullM fs B hNb d1 u₁).toFun y) :=
          (snocPullM fs B hNb d1 u₁).map_add x y
        have h2 : (snocPullM fs B hNb d1 u₂).toFun (QuotMod.rmod.add x y) =
            QuotMod.rmod.add ((snocPullM fs B hNb d1 u₂).toFun x) ((snocPullM fs B hNb d1 u₂).toFun y) :=
          (snocPullM fs B hNb d1 u₂).map_add x y
        rw [h1, h2]
        exact rmod_add_4_swap QuotMod.rmod _ _ _ _
      map_smul := fun r x => by
        have h1 : (snocPullM fs B hNb d1 u₁).toFun (QuotMod.rmod.smul r x) =
            QuotMod.rmod.smul r ((snocPullM fs B hNb d1 u₁).toFun x) :=
          (snocPullM fs B hNb d1 u₁).map_smul r x
        have h2 : (snocPullM fs B hNb d1 u₂).toFun (QuotMod.rmod.smul r x) =
            QuotMod.rmod.smul r ((snocPullM fs B hNb d1 u₂).toFun x) :=
          (snocPullM fs B hNb d1 u₂).map_smul r x
        rw [h1, h2]
        exact (QuotMod.rmod.smul_add r _ _).symm })
    (fun g => snocPullDiag_add_uB fs B hNb g.hNs d1 g.vec u₁ u₂ g.diag) mA

theorem snocPullM_smul_uB (fs : List (Family cr β)) (B : Family cr β)
    {N N'A Nb : Nat} (hNb : B.adm Nb)
    (r : R) (d1 : L cr β N (N'A + Nb)) (uB : B.Obj Nb) (mA : MObj fs N'A) :
    (snocPullM fs B hNb d1 ((B.rmod Nb).smul r uB)).toFun mA =
    QuotMod.rmod.smul r ((snocPullM fs B hNb d1 uB).toFun mA) :=
  QuotMod.ext_of QuotMod.rmod
    (φ := snocPullM fs B hNb d1 ((B.rmod Nb).smul r uB))
    (ψ := {
      toFun := fun x => QuotMod.rmod.smul r ((snocPullM fs B hNb d1 uB).toFun x)
      map_add := fun x y => by
        have h1 : (snocPullM fs B hNb d1 uB).toFun (QuotMod.rmod.add x y) =
            QuotMod.rmod.add ((snocPullM fs B hNb d1 uB).toFun x) ((snocPullM fs B hNb d1 uB).toFun y) :=
          (snocPullM fs B hNb d1 uB).map_add x y
        rw [h1]
        exact QuotMod.rmod.smul_add r _ _
      map_smul := fun s x => by
        have h1 : (snocPullM fs B hNb d1 uB).toFun (QuotMod.rmod.smul s x) =
            QuotMod.rmod.smul s ((snocPullM fs B hNb d1 uB).toFun x) :=
          (snocPullM fs B hNb d1 uB).map_smul s x
        rw [h1]
        exact Eq.trans (QuotMod.rmod.mul_smul r s _).symm
          (Eq.trans (congrArg (fun k => QuotMod.rmod.smul k _) (cr.mul_comm r s))
            (QuotMod.rmod.mul_smul s r _)) })
    (fun g => snocPullDiag_smul_uB fs B hNb g.hNs r d1 g.vec uB g.diag) mA

theorem snocPullM_act_word (fs : List (Family cr β)) (B : Family cr β)
    {N N'A M Nb : Nat} (hNb : B.adm Nb)
    (d : L cr β N (N'A + Nb)) (uB : B.Obj Nb)
    (wA : Word N'A M) (mA : MObj fs M) :
    (snocPullM fs B hNb d uB).toFun ((mFoldFusion fs).act (L.ofWord wA) mA) =
    (snocPullM fs B (adm_add_twoMul B hNb (rWord wA))
      (L.comp d (L.castRight (by omega :
        M + Nb + L.twoMul (rWord wA) = M + (Nb + L.twoMul (rWord wA))) (rhoWord wA Nb)))
      (B.act (L.cdag0Pow Nb (rWord wA)) uB)).toFun mA :=
  QuotMod.ext_of _
    (φ := RLinMap.comp (snocPullM fs B hNb d uB) ((mFoldFusion fs).actLin (L.ofWord wA)))
    (ψ := snocPullM fs B (adm_add_twoMul B hNb (rWord wA))
      (L.comp d (L.castRight (by omega) (rhoWord wA Nb)))
      (B.act (L.cdag0Pow Nb (rWord wA)) uB))
    (fun g => by
      change (snocPullDiag fs B hNb g.hNs d g.vec uB).toFun (L.comp (L.ofWord wA) g.diag) =
        (snocPullDiag fs B (adm_add_twoMul B hNb (rWord wA)) g.hNs
          (L.comp d (L.castRight (by omega) (rhoWord wA Nb)))
          g.vec (B.act (L.cdag0Pow Nb (rWord wA)) uB)).toFun g.diag
      exact snocPullDiag_comp_word fs B hNb g.hNs d g.vec uB wA g.diag) mA

private theorem sumAcc_snoc (b : Nat) (xs : List Nat) (x : Nat) :
    L.sumAcc b (xs ++ [x]) = L.sumAcc b xs + x := by
  rw [L.sumAcc_append]

theorem snocPullM_rel_a (fs : List (Family cr β)) (B : Family cr β)
    {N na Nb : Nat} (hNb : B.adm Nb)
    (j : Nat) (hj1 : 1 ≤ j) (hj : j ≤ na + 1)
    (d1 : L cr β N (na + Nb)) (u : MObj fs (na + 2)) (v : B.Obj Nb) :
    (snocPullM fs B hNb (L.comp d1 (L.castRight (by omega : na + Nb + 2 = na + 2 + Nb)
      (L.c (na + Nb) j (by omega)))) v).toFun u =
    (snocPullM fs B hNb d1 v).toFun ((mFoldFusion fs).act (L.c na j (by omega)) u) := by
  let w : Word na (na + 2) := .cons (.c na j (by omega)) (.nil (na + 2))
  have hw : L.ofWord (cr := cr) (β := β) w = L.c na j (by omega) := rfl
  rw [← hw, snocPullM_act_word]
  have hr : rWord w = 0 := by dsimp [w, rWord]; rw [rGen_c_pos hj1]
  have hrho : rhoWord (cr := cr) (β := β) w Nb =
      L.castRight (by rw [hr]; dsimp [L.twoMul]; omega) (L.c (na + Nb) j (by omega)) :=
    rhoWord_single_c_pos hj1 (by omega)
  have hrw : L.twoMul (rWord w) = 0 := by rw [hr]
  have hsub2 : ∀ (r0 : Nat) (hr0 : r0 = 0) (hNb0 : B.adm (Nb + L.twoMul r0))
      (rh : L cr β (na + Nb) (na + 2 + (Nb + L.twoMul r0)))
      (hrh : rh = L.castRight (by have h2 : L.twoMul r0 = 0 := (by rw [hr0]); rw [hrw, h2]; rfl) (rhoWord w Nb))
      (u' : B.Obj (Nb + L.twoMul r0)) (hu' : u' = B.act (L.cdag0Pow Nb r0) v),
      (snocPullM fs B hNb0 (L.comp d1 rh) u').toFun u =
      (snocPullM fs B hNb (L.comp d1 (L.castRight (by omega) (L.c (na + Nb) j (by omega)))) v).toFun u := by
    intro r0 hr0 hNb0 rh hrh u' hu'; subst hr0; subst hrh
    have hu'' : u' = v := hu'.trans (B.act_id v)
    subst hu''
    rw [hrho, L.castRight_castRight]
  exact (hsub2 (rWord w) hr _ _ rfl _ rfl).symm

theorem snocPullM_rel_c (fs : List (Family cr β)) (B : Family cr β)
    {N Na Nb : Nat} (hNb : B.adm Nb)
    (j : Nat) (hj1 : 1 ≤ j) (hj : j ≤ Na + 1)
    (d1 : L cr β N (Na + 2 + Nb)) (u : MObj fs Na) (v : B.Obj Nb) :
    (snocPullM fs B hNb (L.comp d1 (L.castLeft (by omega : Na + Nb + 2 = Na + 2 + Nb)
      (L.cdag (Na + Nb) j (by omega)))) v).toFun u =
    (snocPullM fs B hNb d1 v).toFun ((mFoldFusion fs).act (L.cdag Na j (by omega)) u) := by
  let w : Word (Na + 2) Na := .cons (.cdag Na j (by omega)) (.nil Na)
  have hw : L.ofWord (cr := cr) (β := β) w = L.cdag Na j (by omega) := rfl
  rw [← hw, snocPullM_act_word]
  have hr : rWord w = 0 := by dsimp [w, rWord]; rw [rGen_cdag_pos hj1]
  have hrho : rhoWord (cr := cr) (β := β) w Nb =
      L.castRight (by rw [hr]; rfl) (L.castLeft (by omega) (L.cdag (Na + Nb) j (by omega))) :=
    rhoWord_single_cdag_pos hj1 (by omega)
  have hrw : L.twoMul (rWord w) = 0 := by rw [hr]
  have hsub2 : ∀ (r0 : Nat) (hr0 : r0 = 0) (hNb0 : B.adm (Nb + L.twoMul r0))
      (rh : L cr β (Na + 2 + Nb) (Na + (Nb + L.twoMul r0)))
      (hrh : rh = L.castRight (by have h2 : L.twoMul r0 = 0 := (by rw [hr0]); rw [hrw, h2]; rfl) (rhoWord w Nb))
      (u' : B.Obj (Nb + L.twoMul r0)) (hu' : u' = B.act (L.cdag0Pow Nb r0) v),
      (snocPullM fs B hNb0 (L.comp d1 rh) u').toFun u =
      (snocPullM fs B hNb (L.comp d1 (L.castLeft (by omega) (L.cdag (Na + Nb) j (by omega)))) v).toFun u := by
    intro r0 hr0 hNb0 rh hrh u' hu'; subst hr0; subst hrh
    have hu'' : u' = v := hu'.trans (B.act_id v)
    subst hu''
    rw [hrho, L.castRight_castRight, L.castRight_rfl]
  exact (hsub2 (rWord w) hr _ _ rfl _ rfl).symm

private theorem c_cdag0Pow (nb r j : Nat) (hj1 : 1 ≤ j) (hj : j ≤ nb + 1) :
    L.comp (L.c (cr := cr) (β := β) (nb + L.twoMul r) (j + r) (by have := L.twoMul_eq r; omega))
      (L.castLeft (by have := L.twoMul_eq r; omega : nb + 2 + L.twoMul r = nb + L.twoMul r + 2)
        (L.cdag0Pow (nb + 2) r)) =
    L.comp (L.cdag0Pow nb r) (L.c nb j (by omega)) := by
  induction r generalizing nb j with
  | zero =>
    dsimp [L.cdag0Pow, L.twoMul]
    rw [L.comp_id, L.id_comp]
  | succ r ih =>
    have htm := L.twoMul_eq r
    have htm1 : L.twoMul (r + 1) = L.twoMul r + 2 := rfl
    have hstep1 : L.cdag0Pow (cr := cr) (β := β) (nb + 2) (r + 1) =
        L.comp (L.cdag (nb + 2 + L.twoMul r) 0 (by omega)) (L.cdag0Pow (nb + 2) r) := rfl
    have hstep2 : L.cdag0Pow (cr := cr) (β := β) nb (r + 1) =
        L.comp (L.cdag (nb + L.twoMul r) 0 (by omega)) (L.cdag0Pow nb r) := rfl
    rw [hstep1, hstep2]
    have hcl : L.castLeft (cr := cr) (β := β) (by have := L.twoMul_eq (r + 1); omega :
          nb + 2 + L.twoMul (r + 1) = nb + L.twoMul (r + 1) + 2)
          (L.comp (cr := cr) (β := β) (L.cdag (nb + 2 + L.twoMul r) 0 (by omega)) (L.cdag0Pow (nb + 2) r)) =
        L.comp (cr := cr) (β := β)
          (L.castLeft (cr := cr) (β := β) (by omega : nb + 2 + L.twoMul r + 2 = nb + L.twoMul (r + 1) + 2)
            (L.cdag (nb + 2 + L.twoMul r) 0 (by omega)))
          (L.cdag0Pow (cr := cr) (β := β) (nb + 2) r) := by
      rw [L.castLeft_comp]
    rw [hcl, ← L.comp_assoc]
    have hcom : L.comp (L.c (cr := cr) (β := β) (nb + L.twoMul (r + 1)) (j + (r + 1)) (by omega))
        (L.castLeft (by omega : nb + 2 + L.twoMul r + 2 = nb + L.twoMul (r + 1) + 2)
          (L.cdag (nb + 2 + L.twoMul r) 0 (by omega))) =
        L.comp (L.cdag (nb + L.twoMul r) 0 (by omega))
          (L.castRight (by omega : nb + L.twoMul r + 2 = nb + 2 + L.twoMul r)
            (L.c (nb + L.twoMul r) (j + r) (by omega))) := by
      have hc0 := (L.cdag0_c (cr := cr) (β := β) (nb + L.twoMul r) (j + r) (by omega) (by omega)).symm
      have hc0_heq : HEq
          (L.comp (L.c (cr := cr) (β := β) (nb + L.twoMul (r + 1)) (j + (r + 1)) (by omega))
            (L.castLeft (by omega : nb + 2 + L.twoMul r + 2 = nb + L.twoMul (r + 1) + 2)
              (L.cdag (nb + 2 + L.twoMul r) 0 (by omega))))
          (L.comp (cr := cr) (β := β) (L.cdag (cr := cr) (β := β) (nb + L.twoMul r) 0 (by omega))
            (L.castRight (cr := cr) (β := β) (by omega : nb + L.twoMul r + 2 = nb + 2 + L.twoMul r)
              (L.c (cr := cr) (β := β) (nb + L.twoMul r) (j + r) (by omega)))) := by
        refine HEq.trans ?_ (HEq.trans (heq_of_eq hc0) ?_)
        · refine L.comp_heq (by omega) (by omega) (by omega) _ _ _ _
            (L.c_heq (by omega) (by omega) (by omega)) ?_
          exact (L.castLeft_heq _ _).trans (L.cdag_heq (by omega) _ _)
        · refine L.comp_heq rfl rfl (by omega) _ _ _ _ HEq.rfl ?_
          exact (L.castRight_heq _ _).symm
      exact eq_of_heq hc0_heq
    rw [hcom, L.comp_assoc (L.cdag (nb + L.twoMul r) 0 _), L.comp_castMiddle, ih nb j hj1 hj, ← L.comp_assoc]

private theorem cdag_cdag0Pow (Nb r j : Nat) (hj1 : 1 ≤ j) (hj : j ≤ Nb + 1) :
    L.comp (L.cdag (cr := cr) (β := β) (Nb + L.twoMul r) (j + r) (by have := L.twoMul_eq r; omega))
      (L.cdag0Pow Nb r) =
    L.comp (L.castLeft (by have := L.twoMul_eq r; omega : Nb + 2 + L.twoMul r = Nb + L.twoMul r + 2)
        (L.cdag0Pow (Nb + 2) r))
      (L.cdag Nb j (by omega)) := by
  induction r generalizing Nb j with
  | zero =>
    dsimp [L.cdag0Pow, L.twoMul]
    rw [L.comp_id, L.id_comp]
  | succ r ih =>
    have htm := L.twoMul_eq r
    have htm1 : L.twoMul (r + 1) = L.twoMul r + 2 := rfl
    have hstep1 : L.cdag0Pow (cr := cr) (β := β) Nb (r + 1) =
        L.comp (L.cdag (Nb + L.twoMul r) 0 (by omega)) (L.cdag0Pow Nb r) := rfl
    have hstep2 : L.cdag0Pow (cr := cr) (β := β) (Nb + 2) (r + 1) =
        L.comp (L.cdag (Nb + 2 + L.twoMul r) 0 (by omega)) (L.cdag0Pow (Nb + 2) r) := rfl
    rw [hstep1, hstep2, ← L.comp_assoc]
    have hcom : L.comp (L.cdag (cr := cr) (β := β) (Nb + L.twoMul (r + 1)) (j + (r + 1)) (by omega))
        (L.cdag (Nb + L.twoMul r) 0 (by omega)) =
        L.comp (L.castLeft (by omega : Nb + 2 + L.twoMul r + 2 = Nb + L.twoMul (r + 1) + 2)
            (L.castRight (by omega : Nb + 2 + L.twoMul r = Nb + L.twoMul r + 2)
              (L.cdag (Nb + 2 + L.twoMul r) 0 (by omega))))
          (L.cdag (Nb + L.twoMul r) (j + r) (by omega)) := by
      have hd0 := (L.cdag0_cdag (cr := cr) (β := β) (Nb + L.twoMul r) (j + r) (by omega) (by omega)).symm
      refine eq_of_heq (HEq.trans ?_ (HEq.trans (heq_of_eq hd0) ?_))
      · exact L.comp_heq (by omega) rfl rfl _ _ _ _ (L.cdag_heq (by omega) (by omega) (by omega)) HEq.rfl
      · refine L.comp_heq (by omega) rfl rfl _ _ _ _ ?_ HEq.rfl
        exact ((L.castLeft_heq _ _).trans ((L.castRight_heq _ _).trans (L.cdag_heq (by omega) _ _))).symm
    rw [hcom, L.comp_assoc, ih Nb j hj1 hj, ← L.comp_assoc]
    rw [L.castLeft_comp, L.comp_castMiddle, L.castLeft_castLeft, L.castLeft_rfl]

theorem snocPullM_rel_b (fs : List (Family cr β)) (B : Family cr β)
    {N Na nb : Nat} (hNb : B.adm (nb + 2)) (hNb' : B.adm nb)
    (j : Nat) (hj1 : 1 ≤ j) (hj : j ≤ nb + 1)
    (d1 : L cr β N (Na + nb)) (u : MObj fs Na) (v : B.Obj (nb + 2)) :
    (snocPullM fs B hNb (L.comp d1 (L.c (Na + nb) (j + Na) (by omega))) v).toFun u =
    (snocPullM fs B hNb' d1 (B.act (L.c nb j (by omega)) v)).toFun u := by
  refine QuotMod.ext_of _
    (φ := snocPullM fs B hNb (L.comp d1 (L.c (Na + nb) (j + Na) (by omega))) v)
    (ψ := snocPullM fs B hNb' d1 (B.act (L.c nb j (by omega)) v))
    (fun g => ?_) u
  change (snocPullDiag fs B hNb g.hNs (L.comp d1 (L.c (Na + nb) (j + Na) (by omega))) g.vec v).toFun g.diag =
    (snocPullDiag fs B hNb' g.hNs d1 g.vec (B.act (L.c nb j (by omega)) v)).toFun g.diag
  refine QuotMod.ext_of _
    (φ := snocPullDiag fs B hNb g.hNs (L.comp d1 (L.c (Na + nb) (j + Na) (by omega))) g.vec v)
    (ψ := snocPullDiag fs B hNb' g.hNs d1 g.vec (B.act (L.c nb j (by omega)) v))
    (fun w => ?_) g.diag
  change snocPullWord fs B hNb g.hNs (L.comp d1 (L.c (Na + nb) (j + Na) (by omega))) g.vec v w =
    snocPullWord fs B hNb' g.hNs d1 g.vec (B.act (L.c nb j (by omega)) v) w
  dsimp only [snocPullWord]
  have htm := L.twoMul_eq (rWord w)
  have hcom := commutation_rho_c (cr := cr) (β := β) w nb j hj1 hj
  have hcom' : L.comp (L.c (cr := cr) (β := β) (Na + nb) (j + Na) (by omega))
      (L.castLeft (by omega : Na + (nb + 2) = Na + nb + 2) (rhoWord w (nb + 2))) =
      L.castRight (by omega : L.sumAcc 0 g.Ns + nb + L.twoMul (rWord w) + 2 = L.sumAcc 0 g.Ns + (nb + 2) + L.twoMul (rWord w))
        (L.comp (rhoWord w nb) (L.c (L.sumAcc 0 g.Ns + nb + L.twoMul (rWord w)) (j + L.sumAcc 0 g.Ns + rWord w) (by omega))) := by
    simpa [L.castLeft_rfl] using hcom
  have hm := mFold_snoc_rel_b fs B g.hNs (B.adm_add2 (adm_add_twoMul B hNb' (rWord w))) (adm_add_twoMul B hNb' (rWord w))
    (j + rWord w) (by omega) (by omega)
    (L.comp d1 (L.castRight (by omega :
      L.sumAcc 0 g.Ns + nb + L.twoMul (rWord w) = L.sumAcc 0 g.Ns + (nb + L.twoMul (rWord w))) (rhoWord w nb)))
    g.vec (B.act (L.castLeft (by omega : nb + 2 + L.twoMul (rWord w) = nb + L.twoMul (rWord w) + 2)
      (L.cdag0Pow (nb + 2) (rWord w))) v)
  have hB_eq : B.act (L.c (nb + L.twoMul (rWord w)) (j + rWord w) (by omega))
      (B.act (L.castLeft (by omega : nb + 2 + L.twoMul (rWord w) = nb + L.twoMul (rWord w) + 2)
        (L.cdag0Pow (nb + 2) (rWord w))) v) =
      B.act (L.cdag0Pow nb (rWord w)) (B.act (L.c nb j (by omega)) v) := by
    rw [← B.act_comp, c_cdag0Pow (cr := cr) (β := β) nb (rWord w) j hj1 hj, B.act_comp]
  have hm_eq : mFoldOf (fs ++ [B]) ⟨g.Ns ++ [nb + L.twoMul (rWord w) + 2],
        mFoldAdm_snoc g.hNs (B.adm_add2 (adm_add_twoMul B hNb' (rWord w))),
        L.comp (L.comp d1 (L.castRight (by omega :
          L.sumAcc 0 g.Ns + nb + L.twoMul (rWord w) = L.sumAcc 0 g.Ns + (nb + L.twoMul (rWord w))) (rhoWord w nb)))
          (L.castRight (by rw [L.sumAcc_append]; simp [L.sumAcc]; omega :
            L.sumAcc 0 g.Ns + (nb + L.twoMul (rWord w)) + 2 = L.sumAcc 0 (g.Ns ++ [nb + L.twoMul (rWord w) + 2]))
            (L.c (L.sumAcc 0 g.Ns + (nb + L.twoMul (rWord w))) ((j + rWord w) + L.sumAcc 0 g.Ns) (by omega))),
        g.vec.snoc (B.act (L.castLeft (by omega : nb + 2 + L.twoMul (rWord w) = nb + L.twoMul (rWord w) + 2)
          (L.cdag0Pow (nb + 2) (rWord w))) v)⟩ =
      mFoldOf (fs ++ [B]) ⟨g.Ns ++ [nb + L.twoMul (rWord w)],
        mFoldAdm_snoc g.hNs (adm_add_twoMul B hNb' (rWord w)),
        L.comp d1 (L.castRight (by rw [L.sumAcc_append]; simp [L.sumAcc]; omega :
          L.sumAcc 0 g.Ns + nb + L.twoMul (rWord w) = L.sumAcc 0 (g.Ns ++ [nb + L.twoMul (rWord w)])) (rhoWord w nb)),
        g.vec.snoc (B.act (L.c (nb + L.twoMul (rWord w)) (j + rWord w) (by omega))
          (B.act (L.castLeft (by omega : nb + 2 + L.twoMul (rWord w) = nb + L.twoMul (rWord w) + 2)
            (L.cdag0Pow (nb + 2) (rWord w))) v))⟩ := by
    refine Eq.trans hm ?_
    congr 1; congr 1; apply eq_of_heq
    refine HEq.trans (L.castRight_heq _ _) ?_
    exact L.comp_heq rfl rfl (by simp [sumAcc_snoc]) _ _ _ _ HEq.rfl
      ((L.castRight_heq _ _).trans (L.castRight_heq _ _).symm)
  rw [← hB_eq, ← hm_eq]
  have hdiag : HEq (L.comp (L.comp d1 (L.c (Na + nb) (j + Na) (by omega)))
      (L.castRight (by simp [sumAcc_snoc]; omega :
        L.sumAcc 0 g.Ns + (nb + 2) + L.twoMul (rWord w) = L.sumAcc 0 (g.Ns ++ [nb + 2 + L.twoMul (rWord w)]))
        (rhoWord w (nb + 2))))
      (L.comp (L.comp d1 (L.castRight (by omega :
          L.sumAcc 0 g.Ns + nb + L.twoMul (rWord w) = L.sumAcc 0 g.Ns + (nb + L.twoMul (rWord w))) (rhoWord w nb)))
        (L.castRight (by simp [sumAcc_snoc]; omega :
          L.sumAcc 0 g.Ns + (nb + L.twoMul (rWord w)) + 2 = L.sumAcc 0 (g.Ns ++ [nb + L.twoMul (rWord w) + 2]))
          (L.c (L.sumAcc 0 g.Ns + (nb + L.twoMul (rWord w))) ((j + rWord w) + L.sumAcc 0 g.Ns) (by omega)))) := by
    refine HEq.trans (by rw [L.comp_assoc d1]) ?_
    refine HEq.trans ?_ (by rw [L.comp_assoc d1])
    refine L.comp_heq rfl rfl (by simp [sumAcc_snoc]; try omega) _ _ _ _ HEq.rfl ?_
    have hL : HEq (L.comp (L.c (cr := cr) (β := β) (Na + nb) (j + Na) (by omega))
        (L.castRight (by simp [sumAcc_snoc]; try omega :
          L.sumAcc 0 g.Ns + (nb + 2) + L.twoMul (rWord w) =
            L.sumAcc 0 (g.Ns ++ [nb + 2 + L.twoMul (rWord w)])) (rhoWord w (nb + 2))))
        (L.comp (L.c (cr := cr) (β := β) (Na + nb) (j + Na) (by omega)) (L.castLeft (by omega : Na + (nb + 2) = Na + nb + 2) (rhoWord w (nb + 2)))) := by
      refine L.comp_heq rfl (by omega) (by simp [sumAcc_snoc]; try omega) _ _ _ _ HEq.rfl ?_
      exact HEq.trans (L.castRight_heq _ _) (L.castLeft_heq _ _).symm
    refine HEq.trans hL (HEq.trans (by rw [hcom']) ?_)
    refine HEq.trans (L.castRight_heq _ _) ?_
    refine L.comp_heq rfl (by omega) (by simp [sumAcc_snoc]; try omega) _ _ _ _
      (L.castRight_heq _ _).symm ?_
    refine HEq.trans ?_ (L.castRight_heq _ _).symm
    have hc_idx := L.c_idx_congr (cr := cr) (β := β) (N := L.sumAcc 0 g.Ns + nb + L.twoMul (rWord w))
      (by omega : j + L.sumAcc 0 g.Ns + rWord w = (j + rWord w) + L.sumAcc 0 g.Ns) (by omega) (by omega)
    rw [hc_idx]
    exact L.c_heq (by omega) _ _
  have hcast_n : mFoldOf (fs ++ [B]) ⟨g.Ns ++ [nb + 2 + L.twoMul (rWord w)],
        mFoldAdm_snoc g.hNs (adm_add_twoMul B hNb (rWord w)),
        L.comp (L.comp d1 (L.c (Na + nb) (j + Na) (by omega)))
          (L.castRight (by rw [L.sumAcc_append]; simp [L.sumAcc]; omega) (rhoWord w (nb + 2))),
        g.vec.snoc (B.act (L.cdag0Pow (nb + 2) (rWord w)) v)⟩ =
      mFoldOf (fs ++ [B]) ⟨g.Ns ++ [nb + L.twoMul (rWord w) + 2],
        mFoldAdm_snoc g.hNs (B.adm_add2 (adm_add_twoMul B hNb' (rWord w))),
        L.comp (L.comp d1 (L.castRight (by omega :
            L.sumAcc 0 g.Ns + nb + L.twoMul (rWord w) = L.sumAcc 0 g.Ns + (nb + L.twoMul (rWord w))) (rhoWord w nb)))
          (L.castRight (by rw [L.sumAcc_append]; simp [L.sumAcc]; omega)
            (L.c (L.sumAcc 0 g.Ns + (nb + L.twoMul (rWord w))) ((j + rWord w) + L.sumAcc 0 g.Ns) (by omega))),
        g.vec.snoc (B.act (L.castLeft (by omega : nb + 2 + L.twoMul (rWord w) = nb + L.twoMul (rWord w) + 2)
          (L.cdag0Pow (nb + 2) (rWord w))) v)⟩ := by
    have hm_c := mFoldOf_snoc_castNb fs B (by omega : nb + 2 + L.twoMul (rWord w) = nb + L.twoMul (rWord w) + 2)
      g.hNs (adm_add_twoMul B hNb (rWord w)) (B.adm_add2 (adm_add_twoMul B hNb' (rWord w)))
      (L.comp (L.comp d1 (L.c (Na + nb) (j + Na) (by omega)))
        (L.castRight (by rw [L.sumAcc_append]; simp [L.sumAcc]; omega) (rhoWord w (nb + 2))))
      g.vec (B.act (L.cdag0Pow (nb + 2) (rWord w)) v)
    rw [hm_c]; congr 1; congr 1
    · apply eq_of_heq
      exact HEq.trans (L.castRight_heq _ _) hdiag
    · have hveq : HEq ((by omega : nb + 2 + L.twoMul (rWord w) = nb + L.twoMul (rWord w) + 2) ▸
            B.act (L.cdag0Pow (cr := cr) (β := β) (nb + 2) (rWord w)) v)
          (B.act (L.castLeft (by omega : nb + 2 + L.twoMul (rWord w) = nb + L.twoMul (rWord w) + 2)
            (L.cdag0Pow (nb + 2) (rWord w))) v) := by
        rw [B.act_castLeft]
      have hsnoc_heq : ∀ (K₁ K₂ : Nat) (hK : K₁ = K₂) (u₁ : B.Obj K₁) (u₂ : B.Obj K₂),
          HEq u₁ u₂ → HEq (g.vec.snoc u₁) (g.vec.snoc u₂) := by
        intro K₁ K₂ hK u₁ u₂ hu; subst hK; rw [eq_of_heq hu]
      exact eq_of_heq (hsnoc_heq _ _ rfl _ _ hveq)
  exact hcast_n

theorem snocPullM_rel_d (fs : List (Family cr β)) (B : Family cr β)
    {N Na Nb : Nat} (hNb : B.adm Nb) (hNb' : B.adm (Nb + 2))
    (j : Nat) (hj1 : 1 ≤ j) (hj : j ≤ Nb + 1)
    (d1 : L cr β N (Na + (Nb + 2))) (u : MObj fs Na) (v : B.Obj Nb) :
    (snocPullM fs B hNb (L.comp d1 (L.castLeft (by omega : Na + Nb + 2 = Na + (Nb + 2))
      (L.cdag (Na + Nb) (j + Na) (by omega)))) v).toFun u =
    (snocPullM fs B hNb' d1 (B.act (L.cdag Nb j (by omega)) v)).toFun u := by
  refine QuotMod.ext_of _
    (φ := snocPullM fs B hNb (L.comp d1 (L.castLeft (by omega) (L.cdag (Na + Nb) (j + Na) (by omega)))) v)
    (ψ := snocPullM fs B hNb' d1 (B.act (L.cdag Nb j (by omega)) v))
    (fun g => ?_) u
  change (snocPullDiag fs B hNb g.hNs (L.comp d1 (L.castLeft (by omega) (L.cdag (Na + Nb) (j + Na) (by omega)))) g.vec v).toFun g.diag =
    (snocPullDiag fs B hNb' g.hNs d1 g.vec (B.act (L.cdag Nb j (by omega)) v)).toFun g.diag
  refine QuotMod.ext_of _
    (φ := snocPullDiag fs B hNb g.hNs (L.comp d1 (L.castLeft (by omega) (L.cdag (Na + Nb) (j + Na) (by omega)))) g.vec v)
    (ψ := snocPullDiag fs B hNb' g.hNs d1 g.vec (B.act (L.cdag Nb j (by omega)) v))
    (fun w => ?_) g.diag
  change snocPullWord fs B hNb g.hNs (L.comp d1 (L.castLeft (by omega) (L.cdag (Na + Nb) (j + Na) (by omega)))) g.vec v w =
    snocPullWord fs B hNb' g.hNs d1 g.vec (B.act (L.cdag Nb j (by omega)) v) w
  dsimp only [snocPullWord]
  have htm := L.twoMul_eq (rWord w)
  have hcom := commutation_rho_cdag (cr := cr) (β := β) w Nb j hj1 hj
  have hm := mFold_snoc_rel_d fs B g.hNs (adm_add_twoMul B hNb (rWord w)) (B.adm_add2 (adm_add_twoMul B hNb (rWord w)))
    (j + rWord w) (by omega) (by omega)
    (L.comp d1 (L.castRight (by omega :
      L.sumAcc 0 g.Ns + (Nb + 2) + L.twoMul (rWord w) = L.sumAcc 0 g.Ns + (Nb + L.twoMul (rWord w) + 2)) (rhoWord w (Nb + 2))))
    g.vec (B.act (L.cdag0Pow Nb (rWord w)) v)
  have hB_eq : B.act (L.cdag (Nb + L.twoMul (rWord w)) (j + rWord w) (by omega)) (B.act (L.cdag0Pow Nb (rWord w)) v) =
      B.act (L.castLeft (by omega : Nb + 2 + L.twoMul (rWord w) = Nb + L.twoMul (rWord w) + 2)
        (L.cdag0Pow (Nb + 2) (rWord w))) (B.act (L.cdag Nb j (by omega)) v) := by
    rw [← B.act_comp, cdag_cdag0Pow Nb (rWord w) j hj1 hj, B.act_comp]
  have hdiag : L.comp (L.comp d1 (L.castLeft (by omega) (L.cdag (Na + Nb) (j + Na) (by omega))))
      (L.castRight (by simp [sumAcc_snoc]; omega :
        L.sumAcc 0 g.Ns + Nb + L.twoMul (rWord w) = L.sumAcc 0 (g.Ns ++ [Nb + L.twoMul (rWord w)]))
        (rhoWord w Nb)) =
      L.comp (L.comp d1 (L.castRight (by omega) (rhoWord w (Nb + 2))))
        (L.castLeft (by omega : L.sumAcc 0 g.Ns + (Nb + L.twoMul (rWord w)) + 2 = L.sumAcc 0 g.Ns + (Nb + L.twoMul (rWord w) + 2))
          (L.castRight (by simp [sumAcc_snoc] :
            L.sumAcc 0 g.Ns + (Nb + L.twoMul (rWord w)) = L.sumAcc 0 (g.Ns ++ [Nb + L.twoMul (rWord w)]))
            (L.cdag (L.sumAcc 0 g.Ns + (Nb + L.twoMul (rWord w))) ((j + rWord w) + L.sumAcc 0 g.Ns) (by omega)))) := by
    apply eq_of_heq
    refine HEq.trans (by rw [L.comp_assoc d1]) ?_
    refine HEq.trans ?_ (by rw [L.comp_assoc d1])
    refine L.comp_heq rfl rfl (by simp [sumAcc_snoc]) _ _ _ _ HEq.rfl ?_
    have hL : HEq (L.comp (L.castLeft (by omega : Na + Nb + 2 = Na + (Nb + 2)) (L.cdag (cr := cr) (β := β) (Na + Nb) (j + Na) (by omega)))
        (L.castRight (by simp [sumAcc_snoc]; try omega :
          L.sumAcc 0 g.Ns + Nb + L.twoMul (rWord w) =
            L.sumAcc 0 (g.Ns ++ [Nb + L.twoMul (rWord w)])) (rhoWord w Nb)))
        (L.comp (L.cdag (cr := cr) (β := β) (Na + Nb) (j + Na) (by omega)) (L.castLeft rfl (rhoWord (cr := cr) (β := β) w Nb))) := by
      refine L.comp_heq (by omega) rfl (by simp [sumAcc_snoc]; try omega) _ _ _ _
        (L.castLeft_heq _ _) (L.castRight_heq _ _)
    have hcom_heq : HEq ((rhoWord (cr := cr) (β := β) w (Nb + 2)).comp
          (L.castLeft (by omega : L.sumAcc 0 g.Ns + Nb + L.twoMul (rWord w) + 2 =
              L.sumAcc 0 g.Ns + (Nb + 2) + L.twoMul (rWord w))
            (L.cdag (cr := cr) (β := β) (L.sumAcc 0 g.Ns + Nb + L.twoMul (rWord w))
              (j + L.sumAcc 0 g.Ns + rWord w) (by omega))))
        ((L.cdag (cr := cr) (β := β) (Na + Nb) (j + Na) (by omega)).comp (L.castLeft rfl (rhoWord (cr := cr) (β := β) w Nb))) := by
      rw [hcom]; exact L.castRight_heq _ _
    refine HEq.trans hL (HEq.trans hcom_heq.symm ?_)
    refine L.comp_heq (by omega) (by omega) (by simp [sumAcc_snoc]; try omega) _ _ _ _
      (L.castRight_heq _ _).symm ?_
    refine HEq.trans (L.castLeft_heq _ _) (HEq.trans ?_ (HEq.trans (L.castRight_heq _ _).symm (L.castLeft_heq _ _).symm))
    have hcd_idx := L.cdag_idx_congr (cr := cr) (β := β) (N := L.sumAcc 0 g.Ns + Nb + L.twoMul (rWord w))
      (by omega : j + L.sumAcc 0 g.Ns + rWord w = (j + rWord w) + L.sumAcc 0 g.Ns) (by omega) (by omega)
    rw [hcd_idx]
    exact L.cdag_heq (by omega) _ _
  rw [hdiag, hm]
  have hm_c := mFoldOf_snoc_castNb fs B (by omega : (Nb + L.twoMul (rWord w)) + 2 = (Nb + 2) + L.twoMul (rWord w))
    g.hNs (B.adm_add2 (adm_add_twoMul B hNb (rWord w))) (adm_add_twoMul B hNb' (rWord w))
    (L.castRight (by simp [sumAcc_snoc] :
        L.sumAcc 0 g.Ns + (Nb + L.twoMul (rWord w) + 2) = L.sumAcc 0 (g.Ns ++ [Nb + L.twoMul (rWord w) + 2]))
      (L.comp d1 (L.castRight (by omega :
          L.sumAcc 0 g.Ns + (Nb + 2) + L.twoMul (rWord w) = L.sumAcc 0 g.Ns + (Nb + L.twoMul (rWord w) + 2))
        (rhoWord w (Nb + 2)))))
    g.vec (B.act (L.cdag (Nb + L.twoMul (rWord w)) (j + rWord w) (by omega)) (B.act (L.cdag0Pow Nb (rWord w)) v))
  rw [hm_c]; congr 1; congr 1
  · apply eq_of_heq
    exact HEq.trans (L.castRight_heq _ _) (HEq.trans (L.castRight_heq _ _)
      (L.comp_heq rfl rfl (by simp [sumAcc_snoc]; omega) _ _ _ _ HEq.rfl
        ((L.castRight_heq _ _).trans (L.castRight_heq _ _).symm)))
  · have hveq : HEq ((by omega : Nb + L.twoMul (rWord w) + 2 = Nb + 2 + L.twoMul (rWord w)) ▸
          B.act (L.cdag (Nb + L.twoMul (rWord w)) (j + rWord w) (by omega)) (B.act (L.cdag0Pow Nb (rWord w)) v))
        (B.act (L.cdag0Pow (Nb + 2) (rWord w)) (B.act (L.cdag Nb j (by omega)) v)) := by
      rw [hB_eq, B.act_castLeft]
      have hcast_eq : ∀ (A₁ A₂ : Nat) (hA : A₁ = A₂) (hB : A₂ = A₁) (x : B.Obj A₂),
          HEq (hB ▸ (hA ▸ x : B.Obj A₁) : B.Obj A₂) x := by
        intro A₁ A₂ hA hB x; subst hA; rfl
      exact hcast_eq (Nb + L.twoMul (rWord w) + 2) (Nb + 2 + L.twoMul (rWord w)) (by omega) (by omega) _
    have hsnoc_heq : ∀ (K₁ K₂ : Nat) (hK : K₁ = K₂) (u₁ : B.Obj K₁) (u₂ : B.Obj K₂),
        HEq u₁ u₂ → HEq (g.vec.snoc u₁) (g.vec.snoc u₂) := by
      intro K₁ K₂ hK u₁ u₂ hu; subst hK; rw [eq_of_heq hu]
    exact eq_of_heq (hsnoc_heq _ _ rfl _ _ hveq)

theorem snocPullM_rel_e (fs : List (Family cr β)) (B : Family cr β)
    {N na Nb : Nat} (hNb : B.adm Nb) (hNb' : B.adm (Nb + 2))
    (d1 : L cr β N (na + 1 + Nb)) (u : MObj fs (na + 1)) (v : B.Obj Nb) :
    (snocPullM fs B hNb (L.comp d1 (L.om (na + 1 + Nb))) v).toFun u =
    (snocPullM fs B hNb' (L.comp d1 (L.c (na + 1 + Nb) (na + 1) (by omega))) (B.act (L.cdag Nb 0 (by omega)) v)).toFun
      ((mFoldFusion fs).act (L.om (na + 1)) u) := by
  refine QuotMod.ext_of _
    (φ := snocPullM fs B hNb (L.comp d1 (L.om (na + 1 + Nb))) v)
    (ψ := RLinMap.comp
      (snocPullM fs B hNb' (L.comp d1 (L.c (na + 1 + Nb) (na + 1) (by omega))) (B.act (L.cdag Nb 0 (by omega)) v))
      ((mFoldFusion fs).actLin (L.om (na + 1))))
    (fun g => ?_) u
  change (snocPullDiag fs B hNb g.hNs (L.comp d1 (L.om (na + 1 + Nb))) g.vec v).toFun g.diag =
    (snocPullDiag fs B hNb' g.hNs (L.comp d1 (L.c (na + 1 + Nb) (na + 1) (by omega))) g.vec
      (B.act (L.cdag Nb 0 (by omega)) v)).toFun (L.comp (L.om (na + 1)) g.diag)
  refine QuotMod.ext_of _
    (φ := snocPullDiag fs B hNb g.hNs (L.comp d1 (L.om (na + 1 + Nb))) g.vec v)
    (ψ := {
      toFun := fun x => (snocPullDiag fs B hNb' g.hNs (L.comp d1 (L.c (na + 1 + Nb) (na + 1) (by omega))) g.vec
        (B.act (L.cdag Nb 0 (by omega)) v)).toFun (L.comp (L.om (na + 1)) x)
      map_add := fun x y => by rw [L.comp_add_right, (snocPullDiag _ B hNb' g.hNs _ g.vec _).map_add]
      map_smul := fun r x => by rw [L.comp_smul_right, (snocPullDiag _ B hNb' g.hNs _ g.vec _).map_smul] })
    (fun w => ?_) g.diag
  let S := L.sumAcc 0 g.Ns
  let r := rWord w
  have htm := L.twoMul_eq r
  let w_om : Word (na + 1) (na + 1) :=
    .cons (.c (na + 1) 0 (by omega)) (.cons (.cdag (na + 1) (na + 2) (by omega)) (.nil (na + 1)))
  have hw_om : L.ofWord (cr := cr) (β := β) w_om = L.om (na + 1) := by
    change L.comp (L.c (na + 1) 0 (by omega)) (L.cdag (na + 1) (na + 2) (by omega)) = L.om (na + 1)
    exact (L.om_eq_c0_cdag_last (na + 1)).symm
  have hr_om : rWord w_om = 1 := rfl
  have hrho_om : rhoWord (cr := cr) (β := β) w_om (Nb + 2) =
      L.castRight (by rw [hr_om]; dsimp [L.twoMul]; omega :
        na + 1 + (Nb + 4) = na + 1 + (Nb + 2) + L.twoMul (rWord w_om))
        (L.c (na + 1 + (Nb + 2)) 0 (by omega)) := by
    change rhoWord (cr := cr) (β := β) (w2 (.c (na + 1) 0 (by omega)) (.cdag (na + 1) (na + 2) (by omega))) (Nb + 2) = _
    rw [rhoWord_w2_c0_cdag (na + 1) (na + 2) (Nb + 2) (by omega) (by omega)]
    congr 1
    rw [L.comp_assoc, L.c_cdag_adj2 (na + 1 + (Nb + 2) + 2) (na + 2) (by omega) (by omega), L.comp_id]
  -- Simplify RHS by pulling w_om and w
  dsimp only
  rw [← hw_om, L.comp_ofWord, snocPullDiag_ofWord, snocPullDiag_ofWord]
  rw [snocPullWord_append]
  -- Unfold snocPullWord on LHS and RHS:
  dsimp only [snocPullWord]
  have hr1 : Nb + 2 + L.twoMul (rWord w_om) = Nb + 4 := by rw [hr_om]; rfl
  -- Cast RHS Nb to Nb + L.twoMul r + 4
  have hr2 : Nb + 2 + L.twoMul (rWord w_om) + L.twoMul r = Nb + L.twoMul r + 4 := by
    rw [hr_om, L.twoMul_eq 1]; omega
  have hm_cast := mFoldOf_snoc_castNb fs B hr2 g.hNs
    (adm_add_twoMul B (adm_add_twoMul B hNb' (rWord w_om)) r)
    (B.adm_add2 (B.adm_add2 (adm_add_twoMul B hNb r)))
    (L.comp (L.comp (L.comp d1 (L.c (na + 1 + Nb) (na + 1) (by omega)))
        (L.castRight (by rw [hr_om]; dsimp [L.twoMul]; omega) (rhoWord w_om (Nb + 2))))
      (L.castRight (by dsimp only [r]; rw [L.sumAcc_append]; simp [L.sumAcc]; omega)
        (rhoWord w (Nb + 2 + L.twoMul (rWord w_om)))))
    g.vec
    (B.act (L.cdag0Pow (Nb + 2 + L.twoMul (rWord w_om)) r)
      (B.act (L.cdag0Pow (Nb + 2) (rWord w_om)) (B.act (L.cdag Nb 0 (by omega)) v)))
  rw [hm_cast]
  -- Actually, in RHS we apply mFold_snoc_rel_a (via rel_a + cdag_last_cdag0Pow) and mFold_snoc_rel_d!
  have hB_clean : B.act (L.c (Nb + L.twoMul r + 2) (r + 1) (by omega))
      (B.act (L.cdag0Pow (Nb + L.twoMul r) 2) (B.act (L.cdag0Pow Nb r) v)) =
      B.act (L.cdag (Nb + L.twoMul r) (Nb + r + 1) (by omega)) (B.act (L.cdag0Pow Nb r) v) := by
    have hc_last := L.cdag_last_cdag0Pow (cr := cr) (β := β) Nb r
    have h1 : B.act (L.cdag0Pow (Nb + L.twoMul r) 2) (B.act (L.cdag0Pow Nb r) v) =
        B.act (L.cdag0Pow Nb (r + 2)) v := by
      rw [← B.act_comp, ← cdag0Pow_add Nb r 2]; rfl
    rw [h1, ← B.act_comp, ← hc_last, B.act_comp]
  -- Now connect RHS diagram to d1 o c (na+1+Nb, 0) o rhoWord w (Nb + 2) o c (S + Nb + 2r + 2, S + r + 1)!
  have hdiag_rhs : L.castRight (by rw [hr2])
      (L.comp (L.comp (L.comp d1 (L.c (na + 1 + Nb) (na + 1) (by omega)))
          (L.castRight (by rw [hr_om]; dsimp [L.twoMul]; omega) (rhoWord w_om (Nb + 2))))
        (L.castRight (by dsimp only [S, r]; simp [sumAcc_snoc]; omega :
          S + (Nb + 2 + L.twoMul (rWord w_om)) + L.twoMul r =
          L.sumAcc 0 (g.Ns ++ [Nb + 2 + L.twoMul (rWord w_om) + L.twoMul r]))
          (rhoWord w (Nb + 2 + L.twoMul (rWord w_om))))) =
      L.comp (L.comp (L.comp d1 (L.c (na + 1 + Nb) 0 (by omega)))
          (L.castRight (by dsimp only [S, r]; simp [sumAcc_snoc]; omega :
            S + (Nb + 2) + L.twoMul r = L.sumAcc 0 (g.Ns ++ [Nb + L.twoMul r + 2]))
            (rhoWord w (Nb + 2))))
        (L.castRight (by dsimp only [S, r]; simp [sumAcc_snoc]; omega :
          L.sumAcc 0 (g.Ns ++ [Nb + L.twoMul r + 2]) + 2 = L.sumAcc 0 (g.Ns ++ [Nb + L.twoMul r + 4]))
          (L.c (L.sumAcc 0 (g.Ns ++ [Nb + L.twoMul r + 2])) ((r + 1) + S) (by dsimp only [S]; simp [sumAcc_snoc]; omega))) := by
    have hc0c : L.comp (L.c (cr := cr) (β := β) (na + 1 + Nb) (na + 1) (by omega))
        (L.c (na + 1 + Nb + 2) 0 (by omega)) =
        L.comp (L.c (na + 1 + Nb) 0 (by omega)) (L.c (na + 1 + Nb + 2) (na + 2) (by omega)) := by
      have h := (L.c0_c (cr := cr) (β := β) (na + 1 + Nb) (na + 2) (by omega) (by omega)).symm
      simpa using h
    have hcom_c := commutation_rho_c (cr := cr) (β := β) w (Nb + 2) 1 (by omega) (by omega)
    apply eq_of_heq
    refine HEq.trans (L.castRight_heq _ _) ?_
    rw [L.comp_assoc d1, L.comp_assoc d1]
    refine HEq.trans ?_ (by rw [L.comp_assoc d1, L.comp_assoc d1])
    refine L.comp_heq rfl rfl (by dsimp only [S, r]; simp [sumAcc_snoc]; omega) _ _ _ _ HEq.rfl ?_
    have hstep1 : HEq (L.comp (L.comp (L.c (cr := cr) (β := β) (na + 1 + Nb) (na + 1) (by omega))
          (L.castRight (by rw [hr_om]; rfl) (rhoWord w_om (Nb + 2))))
          (L.castRight (by try dsimp only [S, r]; try simp [sumAcc_snoc]; try omega :
            S + (Nb + 2 + L.twoMul (rWord w_om)) + L.twoMul r =
              L.sumAcc 0 (g.Ns ++ [Nb + 2 + L.twoMul (rWord w_om) + L.twoMul r]))
            (rhoWord w (Nb + 2 + L.twoMul (rWord w_om)))))
        (L.comp (L.c (cr := cr) (β := β) (na + 1 + Nb) (na + 1) (by omega))
          (L.comp (L.c (cr := cr) (β := β) (na + 1 + Nb + 2) 0 (by omega)) (rhoWord (cr := cr) (β := β) w (Nb + 4)))) := by
      rw [L.comp_assoc (L.c (na + 1 + Nb) (na + 1) _)]
      refine L.comp_heq rfl rfl (by dsimp only [S, r]; simp [sumAcc_snoc]; try omega) _ _ _ _ HEq.rfl ?_
      refine L.comp_heq rfl (by omega) (by dsimp only [S, r]; simp [sumAcc_snoc]; try omega) _ _ _ _ ?_ ?_
      · rw [hrho_om]; exact L.castRight_heq _ _
      · exact HEq.trans (L.castRight_heq _ _) (rhoWord_congr (cr := cr) (β := β) w hr1 |> fun h => by
          rw [h]; exact (L.castLeft_heq _ _).trans (L.castRight_heq _ _))
    refine HEq.trans hstep1 ?_
    rw [← L.comp_assoc (L.c (na + 1 + Nb) (na + 1) _), hc0c, L.comp_assoc (L.c (na + 1 + Nb) 0 _)]
    have hstep2 : HEq (L.comp (L.c (cr := cr) (β := β) (na + 1 + Nb + 2) (na + 2) (by omega)) (rhoWord w (Nb + 4)))
        (L.comp (rhoWord (cr := cr) (β := β) w (Nb + 2))
          (L.castLeft (by dsimp only [S, r]; omega :
            S + Nb + L.twoMul r + 2 = L.sumAcc 0 g.Ns + (Nb + 2) + L.twoMul (rWord w))
            (L.c (cr := cr) (β := β) (S + Nb + L.twoMul r + 2) ((r + 1) + S) (by omega)))) := by
      have hcom_c' : L.comp (L.c (cr := cr) (β := β) (na + 1 + (Nb + 2)) (1 + (na + 1)) (by omega))
          (L.castLeft (by omega) (rhoWord w ((Nb + 2) + 2))) =
          L.castRight (by dsimp only [S, r]; omega) (L.comp (rhoWord w (Nb + 2))
            (L.castLeft rfl (L.c (S + (Nb + 2) + L.twoMul r) (1 + S + r) (by omega)))) := by
        exact hcom_c
      have hL_eq : HEq (L.comp (L.c (cr := cr) (β := β) (na + 1 + Nb + 2) (na + 2) (by omega)) (rhoWord w (Nb + 4)))
          (L.comp (L.c (cr := cr) (β := β) (na + 1 + (Nb + 2)) (1 + (na + 1)) (by omega))
            (L.castLeft (by omega : na + 1 + ((Nb + 2) + 2) = na + 1 + (Nb + 2) + 2) (rhoWord (cr := cr) (β := β) w ((Nb + 2) + 2)))) := by
        refine L.comp_heq (by omega) (by omega) (by omega) _ _ _ _ ?_ ?_
        · have hc := L.c_heq (cr := cr) (β := β) (by omega : na + 1 + Nb + 2 = na + 1 + (Nb + 2))
            (j := na + 2) (by omega) (by omega)
          exact HEq.trans hc (by rw [L.c_idx_congr (by omega : na + 2 = 1 + (na + 1))])
        · exact (L.castLeft_heq _ _).symm
      refine HEq.trans hL_eq (HEq.trans (by rw [hcom_c']) ?_)
      refine HEq.trans (L.castRight_heq _ _) ?_
      refine L.comp_heq (by omega) rfl (by dsimp only [S, r]; omega) _ _ _ _ HEq.rfl ?_
      refine HEq.trans (L.castLeft_heq _ _) (HEq.trans ?_ (L.castLeft_heq _ _).symm)
      rw [L.c_idx_congr (by omega : 1 + S + r = (r + 1) + S)]
      exact L.c_heq (by dsimp only [S, r]; omega)
        (by have htm' := htm; dsimp only [S, r] at htm' ⊢; omega)
        (by have htm' := htm; dsimp only [S, r] at htm' ⊢; omega)
    refine HEq.trans (L.comp_heq rfl rfl (by dsimp only [S, r]; omega) _ _ _ _ HEq.rfl hstep2) ?_
    rw [← L.comp_assoc (L.c (na + 1 + Nb) 0 _)]
    refine L.comp_heq rfl (by dsimp only [S, r]; try simp [sumAcc_snoc]; try omega)
      (by dsimp only [S, r]; try simp [sumAcc_snoc]; try omega) _ _ _ _ ?_ ?_
    · refine L.comp_heq rfl rfl (by dsimp only [S, r]; try simp [sumAcc_snoc]; try omega) _ _ _ _ HEq.rfl ?_
      exact (L.castRight_heq _ _).symm
    · refine HEq.trans ?_ (L.castRight_heq _ _).symm
      exact (L.castLeft_heq _ _).trans (L.c_heq (by dsimp only [S, r]; try simp [sumAcc_snoc]; try omega) _ _)
  -- Apply mFold_snoc_rel_b to absorb c_{r+1} into B, then hB_clean, then mFold_snoc_rel_d!
  have hB_r2_val : ∀ (A1 A2 : Nat) (hA : A1 = A2) (x : B.Obj A1) (y : B.Obj A2) (hxy : HEq x y),
      (hA ▸ x : B.Obj A2) = y := by
    intro A1 A2 hA x y hxy; subst hA; cases hxy; rfl
  have hB_r_heq : HEq (hr2 ▸ B.act (L.cdag0Pow (Nb + 2 + L.twoMul (rWord w_om)) r)
      (B.act (L.cdag0Pow (Nb + 2) (rWord w_om)) (B.act (L.cdag Nb 0 (by omega)) v)))
      (B.act (L.cdag0Pow (Nb + L.twoMul r) 2) (B.act (L.cdag0Pow Nb r) v)) := by
    have hsub_heq : ∀ (r0 : Nat) (hr0 : r0 = 1) (hN : Nb + 2 + L.twoMul r0 + L.twoMul r = Nb + L.twoMul r + 4),
        HEq (hN ▸ B.act (L.cdag0Pow (cr := cr) (β := β) (Nb + 2 + L.twoMul r0) r)
          (B.act (L.cdag0Pow (Nb + 2) r0) (B.act (L.cdag Nb 0 (by omega)) v)))
          (B.act (L.cdag0Pow (Nb + L.twoMul r) 2) (B.act (L.cdag0Pow Nb r) v)) := by
      intro r0 hr0 hN; subst hr0
      have hc0 : B.act (L.cdag (Nb + 2) 0 (by omega)) (B.act (L.cdag Nb 0 (by omega)) v) =
          B.act (L.cdag0Pow Nb 2) v := by
        rw [← B.act_comp]; rfl
      have hc1 : B.act (L.cdag0Pow (Nb + 2) 1) (B.act (L.cdag Nb 0 (by omega)) v) =
          B.act (L.cdag0Pow Nb 2) v := by
        dsimp [L.cdag0Pow]; rw [L.comp_id]; exact hc0
      rw [hc1]
      have hcast_heq : ∀ (X Y : Nat) (h : X = Y) (z : B.Obj X),
          HEq (h ▸ z : B.Obj Y) z := by
        intro X Y h z; subst h; rfl
      have hsub_step : ∀ (K : Nat) (hK : K = Nb + L.twoMul 2)
          (hA : Nb + L.twoMul (2 + r) = K + L.twoMul r)
          (u₀ : B.Obj K) (hu₀ : HEq u₀ (B.act (L.cdag0Pow Nb 2) v)),
          HEq (B.act (L.cdag0Pow (cr := cr) (β := β) K r) u₀)
              (B.act (L.cdag0Pow (cr := cr) (β := β) Nb (2 + r)) v) := by
        intro K hK hA u₀ hu₀; subst hK; cases hu₀
        have hR : B.act (L.cdag0Pow (cr := cr) (β := β) Nb (2 + r)) v =
            B.act (L.castLeft (by have := L.twoMul_eq 2; have := L.twoMul_eq r; have := L.twoMul_eq (2 + r); omega)
              (L.cdag0Pow (Nb + L.twoMul 2) r)) (B.act (L.cdag0Pow Nb 2) v) := by
          rw [← cdag0Pow_add Nb 2 r, B.act_comp]
        rw [hR, B.act_castLeft]
        exact (hcast_heq _ _ _ _).symm
      have h1_heq := hsub_step (Nb + 2 + L.twoMul 1) (by dsimp [L.twoMul])
        (by rw [L.twoMul_eq (2 + r), L.twoMul_eq r]; dsimp [L.twoMul]; omega) _ HEq.rfl
      have h2_heq : HEq (B.act (L.cdag0Pow (cr := cr) (β := β) Nb (2 + r)) v)
          (B.act (L.cdag0Pow (Nb + L.twoMul r) 2) (B.act (L.cdag0Pow Nb r) v)) := by
        have hsub_k : ∀ (k : Nat) (hk : k = r + 2),
            HEq (B.act (L.cdag0Pow (cr := cr) (β := β) Nb k) v)
              (B.act (L.cdag0Pow (Nb + L.twoMul r) 2) (B.act (L.cdag0Pow Nb r) v)) := by
          intro k hk; subst hk
          have hL : B.act (L.cdag0Pow (cr := cr) (β := β) Nb (r + 2)) v =
              B.act (L.castLeft (by have := L.twoMul_eq r; have := L.twoMul_eq 2; have := L.twoMul_eq (r + 2); omega)
                (L.cdag0Pow (Nb + L.twoMul r) 2)) (B.act (L.cdag0Pow Nb r) v) := by
            rw [← cdag0Pow_add Nb r 2, B.act_comp]
          rw [hL, B.act_castLeft]
        exact hsub_k (2 + r) (by omega)
      exact HEq.trans (hcast_heq _ _ hN _) (HEq.trans h1_heq h2_heq)
    exact hsub_heq (rWord w_om) hr_om hr2
  rw [hB_r2_val _ _ rfl _ _ hB_r_heq, hdiag_rhs]
  have hm_b_cast : mFoldOf (fs ++ [B]) ⟨g.Ns ++ [Nb + L.twoMul r + 4],
        mFoldAdm_snoc g.hNs (B.adm_add2 (B.adm_add2 (adm_add_twoMul B hNb r))),
        L.comp (L.comp (L.comp d1 (L.c (na + 1 + Nb) 0 (by omega)))
            (L.castRight (by dsimp only [S, r]; simp [sumAcc_snoc]; omega :
              S + (Nb + 2) + L.twoMul (rWord w) = L.sumAcc 0 (g.Ns ++ [Nb + L.twoMul r + 2])) (rhoWord w (Nb + 2))))
          (L.castRight (by simp [sumAcc_snoc]; omega)
            (L.c (L.sumAcc 0 (g.Ns ++ [Nb + L.twoMul r + 2])) ((r + 1) + S) (by dsimp only [S]; simp [sumAcc_snoc]; omega))),
        g.vec.snoc (B.act (L.cdag0Pow (Nb + L.twoMul r) 2) (B.act (L.cdag0Pow Nb r) v))⟩ =
      mFoldOf (fs ++ [B]) ⟨g.Ns ++ [Nb + L.twoMul r + 2],
        mFoldAdm_snoc g.hNs (B.adm_add2 (adm_add_twoMul B hNb r)),
        L.castRight (by simp [sumAcc_snoc]; try omega :
            L.sumAcc 0 g.Ns + (Nb + L.twoMul r + 2) = L.sumAcc 0 (g.Ns ++ [Nb + L.twoMul r + 2]))
          (L.comp (L.comp d1 (L.c (na + 1 + Nb) 0 (by omega)))
            (L.castRight (by dsimp only [r]; omega :
              S + (Nb + 2) + L.twoMul r = L.sumAcc 0 g.Ns + (Nb + L.twoMul r + 2)) (rhoWord w (Nb + 2)))),
        g.vec.snoc (B.act (L.c (Nb + L.twoMul r + 2) (r + 1) (by omega))
          (B.act (L.cdag0Pow (Nb + L.twoMul r) 2) (B.act (L.cdag0Pow Nb r) v)))⟩ := by
    have hsub_mb : ∀ (K : Nat) (hK : K = Nb + L.twoMul r + 2)
        (hKb : B.adm K) (hKb2 : B.adm (K + 2))
        (d_m : L cr β N (L.sumAcc 0 g.Ns + K))
        (v₂ : B.Obj (K + 2)),
        mFoldOf (fs ++ [B]) ⟨g.Ns ++ [K + 2], mFoldAdm_snoc g.hNs hKb2,
          L.comp d_m (L.castRight (by simp [sumAcc_snoc]; omega)
            (L.c (L.sumAcc 0 g.Ns + K) ((r + 1) + L.sumAcc 0 g.Ns) (by omega))),
          g.vec.snoc v₂⟩ =
        mFoldOf (fs ++ [B]) ⟨g.Ns ++ [K], mFoldAdm_snoc g.hNs hKb,
          L.castRight (by simp [sumAcc_snoc]) d_m,
          g.vec.snoc (B.act (L.c K (r + 1) (by omega)) v₂)⟩ := by
      intro K hK hKb hKb2 d_m v₂; subst hK
      exact mFold_snoc_rel_b fs B g.hNs hKb2 hKb (r + 1) (by omega) (by omega) d_m g.vec v₂
    have hfin := hsub_mb (Nb + L.twoMul r + 2) rfl
      (B.adm_add2 (adm_add_twoMul B hNb r))
      (B.adm_add2 (B.adm_add2 (adm_add_twoMul B hNb r)))
      (L.comp (L.comp d1 (L.c (na + 1 + Nb) 0 (by omega)))
        (L.castRight (by dsimp only [S, r]; omega :
          S + (Nb + 2) + L.twoMul (rWord w) = L.sumAcc 0 g.Ns + (Nb + L.twoMul r + 2)) (rhoWord w (Nb + 2))))
      (B.act (L.cdag0Pow (Nb + L.twoMul r) 2) (B.act (L.cdag0Pow Nb r) v))
    refine Eq.trans ?_ hfin
    congr 1; congr 1
    apply eq_of_heq
    refine L.comp_heq rfl (by simp [sumAcc_snoc])
      (by simp [sumAcc_snoc]) _ _ _ _ ?_ ?_
    · exact L.comp_heq rfl rfl (by simp [sumAcc_snoc]) _ _ _ _ HEq.rfl
        ((L.castRight_heq _ _).trans (L.castRight_heq _ _).symm)
    · refine HEq.trans (L.castRight_heq _ _) (HEq.trans ?_ (L.castRight_heq _ _).symm)
      exact L.c_heq (by simp [sumAcc_snoc]) _ _
  rw [hm_b_cast, hB_clean]
  have hm_d := mFold_snoc_rel_d fs B g.hNs (adm_add_twoMul B hNb r) (B.adm_add2 (adm_add_twoMul B hNb r))
    (Nb + r + 1) (by omega) (by omega)
    (L.comp (L.comp d1 (L.c (na + 1 + Nb) 0 (by omega)))
      (L.castRight (by dsimp only [S, r]; omega :
        S + (Nb + 2) + L.twoMul r = L.sumAcc 0 g.Ns + (Nb + L.twoMul r + 2)) (rhoWord w (Nb + 2))))
    g.vec (B.act (L.cdag0Pow Nb r) v)
  have hm_d_cast : mFoldOf (fs ++ [B]) ⟨g.Ns ++ [Nb + L.twoMul r + 2],
        mFoldAdm_snoc g.hNs (B.adm_add2 (adm_add_twoMul B hNb r)),
        L.castRight (by simp [sumAcc_snoc]; try omega :
            L.sumAcc 0 g.Ns + (Nb + L.twoMul r + 2) = L.sumAcc 0 (g.Ns ++ [Nb + L.twoMul r + 2]))
          (L.comp (L.comp d1 (L.c (na + 1 + Nb) 0 (by omega)))
            (L.castRight (by dsimp only [S, r]; omega :
              S + (Nb + 2) + L.twoMul r = L.sumAcc 0 g.Ns + (Nb + L.twoMul r + 2)) (rhoWord w (Nb + 2)))),
        g.vec.snoc (B.act (L.cdag (Nb + L.twoMul r) (Nb + r + 1) (by omega)) (B.act (L.cdag0Pow Nb r) v))⟩ =
      mFoldOf (fs ++ [B]) ⟨g.Ns ++ [Nb + L.twoMul r],
        mFoldAdm_snoc g.hNs (adm_add_twoMul B hNb r),
        L.comp (L.comp (L.comp d1 (L.c (na + 1 + Nb) 0 (by omega)))
            (L.castRight (by dsimp only [S, r]; omega :
              S + (Nb + 2) + L.twoMul r = L.sumAcc 0 g.Ns + (Nb + L.twoMul r + 2)) (rhoWord w (Nb + 2))))
          (L.castLeft (by omega : L.sumAcc 0 g.Ns + (Nb + L.twoMul r) + 2 = L.sumAcc 0 g.Ns + (Nb + L.twoMul r + 2))
            (L.castRight (by simp [sumAcc_snoc]; try omega :
                L.sumAcc 0 g.Ns + (Nb + L.twoMul r) = L.sumAcc 0 (g.Ns ++ [Nb + L.twoMul r]))
              (L.cdag (L.sumAcc 0 g.Ns + (Nb + L.twoMul r)) ((Nb + r + 1) + L.sumAcc 0 g.Ns) (by omega)))),
        g.vec.snoc (B.act (L.cdag0Pow Nb r) v)⟩ := by
    exact hm_d.symm
  rw [hm_d_cast]
  congr 1; congr 1
  -- Finally prove the diagram equals d1 ∘ om (na + 1 + Nb) ∘ castRight _ (rhoWord w Nb) using commutation_rho_cdag + om_eq_c0_cdag_last!
  have hcom_cdag := commutation_rho_cdag (cr := cr) (β := β) w Nb (Nb + 1) (by omega) (by omega)
  apply eq_of_heq
  rw [L.comp_assoc d1, L.comp_assoc d1, L.comp_assoc d1]
  refine L.comp_heq rfl rfl (by dsimp only [S, r]; try simp [sumAcc_snoc]; try omega) _ _ _ _ HEq.rfl ?_
  have h_mid_to_lhs : HEq (L.comp (L.comp (L.c (cr := cr) (β := β) (na + 1 + Nb) 0 (by omega))
        (L.castRight (by dsimp only [S, r]; omega :
          S + (Nb + 2) + L.twoMul r = L.sumAcc 0 g.Ns + (Nb + L.twoMul r + 2)) (rhoWord w (Nb + 2))))
        (L.castLeft (by omega : L.sumAcc 0 g.Ns + (Nb + L.twoMul r) + 2 = L.sumAcc 0 g.Ns + (Nb + L.twoMul r + 2))
          (L.castRight (by simp [sumAcc_snoc] :
            L.sumAcc 0 g.Ns + (Nb + L.twoMul r) = L.sumAcc 0 (g.Ns ++ [Nb + L.twoMul r]))
            (L.cdag (cr := cr) (β := β) (L.sumAcc 0 g.Ns + (Nb + L.twoMul r)) ((Nb + r + 1) + L.sumAcc 0 g.Ns) (by omega)))))
      (L.comp (L.c (cr := cr) (β := β) (na + 1 + Nb) 0 (by omega))
        (L.comp (rhoWord w (Nb + 2))
          (L.castLeft (by dsimp only [S, r]; omega : S + Nb + L.twoMul r + 2 = S + (Nb + 2) + L.twoMul r)
            (L.cdag (cr := cr) (β := β) (S + Nb + L.twoMul r) ((Nb + 1) + S + r) (by omega))))) := by
    rw [L.comp_assoc (L.c (na + 1 + Nb) 0 _)]
    refine L.comp_heq rfl rfl (by dsimp only [S, r]; try simp [sumAcc_snoc]; try omega) _ _ _ _ HEq.rfl ?_
    refine L.comp_heq rfl (by dsimp only [r]; try omega)
      (by dsimp only [S, r]; try simp [sumAcc_snoc]; try omega) _ _ _ _ (L.castRight_heq _ _) ?_
    refine HEq.trans (L.castLeft_heq _ _) (HEq.trans (L.castRight_heq _ _) ?_)
    refine HEq.trans ?_ (L.castLeft_heq _ _).symm
    rw [L.cdag_idx_congr (by omega : Nb + r + 1 + L.sumAcc 0 g.Ns = Nb + 1 + S + r)]
    exact L.cdag_heq (by dsimp only [S, r]; omega)
      (by have htm' := htm; dsimp only [S, r] at htm' ⊢; omega)
      (by have htm' := htm; dsimp only [S, r] at htm' ⊢; omega)
  refine HEq.trans ?_ h_mid_to_lhs.symm
  have hr_heq : HEq (L.comp (L.c (cr := cr) (β := β) (na + 1 + Nb) 0 (by omega))
        ((rhoWord w (Nb + 2)).comp
          (L.castLeft (by dsimp only [S, r]; omega : S + Nb + L.twoMul r + 2 = S + (Nb + 2) + L.twoMul r)
            (L.cdag (cr := cr) (β := β) (S + Nb + L.twoMul r) ((Nb + 1) + S + r) (by omega)))))
      (L.comp (L.om (na + 1 + Nb)) (L.castLeft rfl (rhoWord (cr := cr) (β := β) w Nb))) := by
    rw [hcom_cdag]
    refine HEq.trans (L.comp_heq rfl rfl (by try dsimp only [S, r]; try omega) _ _ _ _ HEq.rfl (L.castRight_heq _ _)) ?_
    rw [← L.comp_assoc (L.c (na + 1 + Nb) 0 _)]
    have hcd_idx := L.cdag_idx_congr (cr := cr) (β := β) (N := na + 1 + Nb)
      (by omega : Nb + 1 + (na + 1) = na + 1 + Nb + 1) (by omega) (by omega)
    rw [hcd_idx, ← L.om_eq_c0_cdag_last (na + 1 + Nb)]
  refine HEq.trans ?_ hr_heq.symm
  refine L.comp_heq rfl rfl (by rw [sumAcc_snoc]; omega) _ _ _ _ HEq.rfl ?_
  exact (L.castRight_heq _ _).trans (L.castLeft_heq _ _).symm

end IteratedIso

/-! ## 7. Base Case (m = 1), Inductive Step (snoc), and Main Theorem (Iterated Binary = m-Fold Fusion) -/

section FinalIso
variable {R : Type} {cr : CRing R} {β : R}

-- Helper: cast on L.castRight preserves addition and scalar multiplication
private theorem castRight_add {N M₁ M₂ : Nat} (h : M₁ = M₂) (d1 d2 : L cr β N M₁) :
    L.castRight h ((L.rmod N M₁).add d1 d2) =
    (L.rmod N M₂).add (L.castRight h d1) (L.castRight h d2) := by
  subst h; rfl

private theorem castRight_smul {N M₁ M₂ : Nat} (h : M₁ = M₂) (r : R) (d1 : L cr β N M₁) :
    L.castRight h ((L.rmod N M₁).smul r d1) =
    (L.rmod N M₂).smul r (L.castRight h d1) := by
  subst h; rfl

-- Helper: mOneEval evaluates a generator MGen [F] N into F.Obj N
private def mOneEval (F : Family cr β) {N : Nat} (g : MGen [F] N) : F.Obj N :=
  match g with
  | ⟨[N₁], _, d, (u, PUnit.unit)⟩ => F.act (L.castRight (Nat.zero_add N₁) d) u
  | ⟨[], h, _, _⟩ => False.elim h
  | ⟨_ :: _ :: _, h, _, _⟩ => False.elim (by dsimp [mFoldAdm] at h; exact h.2)

private def mOneToFun (F : Family cr β) (N : Nat) :
    RLinMap ((mFoldFusion [F]).rmod N) (F.rmod N) :=
  QuotMod.lift (F.rmod N) (mOneEval F) (by
    intro x y hrel
    cases hrel with
    | lin_diag_add hNs d1 d2 vec =>
      rename_i Ns
      cases Ns with
      | nil => exact False.elim hNs
      | cons N₁ Ns' =>
        cases Ns' with
        | nil =>
          rcases vec with ⟨u, pu⟩
          cases pu
          change F.act (L.castRight (Nat.zero_add N₁) ((L.rmod N (L.sumAcc 0 [N₁])).add d1 d2)) u = _
          rw [castRight_add, F.act_add_left]
          rfl
        | cons _ _ => exact False.elim (by dsimp [mFoldAdm] at hNs; exact hNs.2)
    | lin_diag_smul hNs r d1 vec =>
      rename_i Ns
      cases Ns with
      | nil => exact False.elim hNs
      | cons N₁ Ns' =>
        cases Ns' with
        | nil =>
          rcases vec with ⟨u, pu⟩
          cases pu
          change F.act (L.castRight (Nat.zero_add N₁) ((L.rmod N (L.sumAcc 0 [N₁])).smul r d1)) u = _
          rw [castRight_smul, F.act_smul_left]
          rfl
        | cons _ _ => exact False.elim (by dsimp [mFoldAdm] at hNs; exact hNs.2)
    | lin_vec_add hNs d1 hadd =>
      cases hadd with
      | here u₁ u₂ rest =>
        rename_i N₁ Ns'
        cases Ns' with
        | nil =>
          cases rest
          change F.act _ ((F.rmod _).add u₁ u₂) = _
          rw [F.act_add_right]
          rfl
        | cons _ _ => exact False.elim (by dsimp [mFoldAdm] at hNs; exact hNs.2)
      | there u h =>
        rename_i _ Ns' _ _ _
        cases h
    | lin_vec_smul hNs r d1 hsmul =>
      cases hsmul with
      | here u rest =>
        rename_i N₁ Ns'
        cases Ns' with
        | nil =>
          cases rest
          change F.act _ ((F.rmod _).smul r u) = _
          rw [F.act_smul_right]
          rfl
        | cons _ _ => exact False.elim (by dsimp [mFoldAdm] at hNs; exact hNs.2)
      | there u h =>
        cases h
    | @rel_a _ _ Ns₁ Ns₂ hNs₁ v₁ v₂ j hc d1 =>
      cases hc with
      | @here _ _ _ _ n Ns hj1 hj u rest =>
        cases Ns with
        | nil =>
          cases rest
          dsimp only [QuotMod.evalExpr, mOneEval]
          have hidx : j - 0 = j := Nat.sub_zero j
          have hsub : ∀ (X Y : Nat) (hX : X = n) (hY : Y = n + 2)
              (hs : Y = X + 2) (h1 : Y = n + 2) (h2 : X = n)
              (hX0 : j - 0 < X + 2) (hn0 : j < n + 2) (d : L cr β N X),
              L.castRight h1 (L.comp d (L.castRight hs.symm (L.c (cr := cr) (β := β) X (j - 0) hX0))) =
              L.comp (L.castRight h2 d) (L.c (cr := cr) (β := β) n j hn0) := by
            intro X Y hX hY hs h1 h2 hX0 hn0 d
            subst hX; subst hY
            simp only [L.castRight_rfl]
            rw [L.c_idx_congr hidx]
          change F.act (L.castRight (Nat.zero_add (n + 2))
            (L.comp d1 (L.castRight _ (L.c (L.sumAcc 0 [n]) (j - 0) _)))) u =
            F.act (L.castRight (Nat.zero_add n) d1) (F.act (L.c n (j - 0) _) u)
          rw [hsub (L.sumAcc 0 [n]) (L.sumAcc 0 [n + 2]) (Nat.zero_add n) (Nat.zero_add (n + 2))
            (by simp [L.sumAcc]) (Nat.zero_add (n + 2)) (Nat.zero_add n) _ (by omega) d1]
          rw [F.act_comp]
          congr 1
        | cons _ _ => exact False.elim (by dsimp [mFoldAdm] at hNs₁; exact hNs₁.2)
      | there u h => cases h
    | @rel_b _ _ Ns₁ Ns₂ hNs₁ v₁ v₂ j hc d1 =>
      cases hc with
      | @here _ _ _ _ n Ns hj1 hj u rest =>
        cases Ns with
        | nil =>
          cases rest
          dsimp only [QuotMod.evalExpr, mOneEval]
          have hidx : j - 0 = j := Nat.sub_zero j
          have hsub : ∀ (X Y : Nat) (hX : X = n) (hY : Y = n + 2)
              (hs : X + 2 = Y) (h1 : X = n) (h2 : Y = n + 2)
              (hX0 : j - 0 < X + 2) (hn0 : j < n + 2) (d : L cr β N Y),
              L.castRight h1 (L.comp d (L.castLeft hs (L.cdag (cr := cr) (β := β) X (j - 0) hX0))) =
              L.comp (L.castRight h2 d) (L.cdag (cr := cr) (β := β) n j hn0) := by
            intro X Y hX hY hs h1 h2 hX0 hn0 d
            subst hX; subst hY
            simp only [L.castLeft_rfl, L.castRight_rfl]
            rw [L.cdag_idx_congr hidx]
          change F.act (L.castRight (Nat.zero_add n)
            (L.comp d1 (L.castLeft _ (L.cdag (L.sumAcc 0 [n]) (j - 0) _)))) u =
            F.act (L.castRight (Nat.zero_add (n + 2)) d1) (F.act (L.cdag n (j - 0) _) u)
          rw [hsub (L.sumAcc 0 [n]) (L.sumAcc 0 [n + 2]) (Nat.zero_add n) (Nat.zero_add (n + 2))
            (by simp [L.sumAcc]) (Nat.zero_add n) (Nat.zero_add (n + 2)) _ (by omega) d1]
          rw [F.act_comp]
          congr 1
        | cons _ _ => exact False.elim (by dsimp [mFoldAdm] at hNs₁; exact hNs₁.2)
      | there u h => cases h
    | @rel_c _ _ _ na rNs hNs hNs' d1 u₁ rVec =>
      cases rNs with
      | nil =>
        cases rVec
        dsimp only [QuotMod.evalExpr, mOneEval, MFamVec.mapCdags0]
        have hsub : ∀ (X : Nat) (hX : X = na + 1)
            (hL1 : L.sumAcc (na + 1) [] = X) (hR1 : L.sumAcc (na + 1) [] + L.twoMul 0 = X)
            (h0 : X = na + 1) (d : L cr β N X),
            L.castRight h0 (L.comp d (L.om X)) =
            L.comp (L.castRight h0 (L.comp d (L.castLeft hL1 (L.castRight hR1 (L.id (na + 1))))))
              (L.om (na + 1)) := by
          intro X hX hL1 hR1 h0 d
          subst hX
          simp only [L.castLeft_rfl, L.castRight_rfl, L.comp_id]
        change F.act (L.castRight (Nat.zero_add (na + 1)) (L.comp d1 (L.om (L.sumAcc 0 [na + 1])))) u₁ =
          F.act (L.castRight (Nat.zero_add (na + 1))
            (L.comp d1 (L.castLeft _ (L.castRight _ (L.cChainAt (na + 1) (na + 1) [] _)))))
            (F.act (L.om (na + 1)) u₁)
        rw [← F.act_comp]
        congr 1
        exact hsub (L.sumAcc 0 [na + 1]) (Nat.zero_add (na + 1)) _ _ (Nat.zero_add (na + 1)) d1
      | cons _ _ => exact False.elim (by dsimp [mFoldAdm] at hNs; exact hNs.2))

private def mOneOf (F : Family cr β) {M N : Nat} (hN : F.adm N)
    (d : L cr β M N) (u : F.Obj N) : MObj [F] M :=
  mFoldOf [F] ⟨[N], ⟨hN, trivial⟩, L.castRight (Nat.zero_add N).symm d, (u, PUnit.unit)⟩

private theorem mOneOf_add_vec (F : Family cr β) {M N : Nat} (hN : F.adm N)
    (d : L cr β M N) (u₁ u₂ : F.Obj N) :
    mOneOf F hN d ((F.rmod N).add u₁ u₂) =
    QuotMod.rmod.add (mOneOf F hN d u₁) (mOneOf F hN d u₂) := by
  have hAdm : mFoldAdm [F] [N] := ⟨hN, trivial⟩
  exact QuotMod.sound (MRel.lin_vec_add (cr := cr) (β := β) (fs := [F]) hAdm _
    (MVecAdd.here (fs := []) (Ns := []) u₁ u₂ PUnit.unit))

private theorem mOneOf_smul_vec (F : Family cr β) {M N : Nat} (hN : F.adm N)
    (r : R) (d : L cr β M N) (u : F.Obj N) :
    mOneOf F hN d ((F.rmod N).smul r u) =
    QuotMod.rmod.smul r (mOneOf F hN d u) := by
  have hAdm : mFoldAdm [F] [N] := ⟨hN, trivial⟩
  exact QuotMod.sound (MRel.lin_vec_smul (cr := cr) (β := β) (fs := [F]) hAdm r _
    (MVecSmul.here (fs := []) (Ns := []) u PUnit.unit))

private theorem mOneOf_rel_a (F : Family cr β) {M n : Nat} (hN2 : F.adm (n + 2)) (hN : F.adm n)
    (j : Nat) (hj1 : 1 ≤ j) (hj : j ≤ n + 1) (d1 : L cr β M n) (u : F.Obj (n + 2)) :
    mOneOf F hN2 (L.comp d1 (L.c n j (by omega))) u =
    mOneOf F hN d1 (F.act (L.c n j (by omega)) u) := by
  have hAdm2 : mFoldAdm [F] [n + 2] := ⟨hN2, trivial⟩
  have hc : MVecC (cr := cr) (β := β) 0 j (fs := [F]) (Ns₁ := [n + 2]) (Ns₂ := [n])
      (u, PUnit.unit) (F.act (L.c n (j - 0) (by omega)) u, PUnit.unit) :=
    MVecC.here (fs := []) (Ns := []) (by omega) (by omega) u PUnit.unit
  have hrel : mFoldOf [F] ⟨[n + 2], hAdm2,
        L.comp (L.castRight (Nat.zero_add n).symm d1)
          (L.castRight hc.sum.symm (L.c (L.sumAcc 0 [n]) j (by have := hc.bound; omega))),
        (u, PUnit.unit)⟩ =
      mFoldOf [F] ⟨[n], hc.adm hAdm2, L.castRight (Nat.zero_add n).symm d1,
        (F.act (L.c n (j - 0) (by omega)) u, PUnit.unit)⟩ :=
    QuotMod.sound (MRel.rel_a (fs := [F]) (cr := cr) (β := β)
      (Ns₁ := [n + 2]) (Ns₂ := [n]) hAdm2 j hc (L.castRight (Nat.zero_add n).symm d1))
  have hL : L.castRight (Nat.zero_add (n + 2)).symm (L.comp d1 (L.c n j (by omega))) =
      L.comp (L.castRight (Nat.zero_add n).symm d1)
        (L.castRight hc.sum.symm (L.c (L.sumAcc 0 [n]) j (by have := hc.bound; omega))) := by
    have hsub : ∀ (X Y : Nat) (hX : X = n) (hY : Y = n + 2)
        (hs : Y = X + 2) (hjn : j < n + 2) (hjx : j < X + 2),
        L.castRight hY.symm (L.comp d1 (L.c (cr := cr) (β := β) n j hjn)) =
        L.comp (L.castRight hX.symm d1) (L.castRight hs.symm (L.c (cr := cr) (β := β) X j hjx)) := by
      intro X Y hX hY hs hjn hjx
      subst hX; subst hY
      simp only [L.castRight_rfl]
    exact hsub (L.sumAcc 0 [n]) (L.sumAcc 0 [n + 2]) (Nat.zero_add n) (Nat.zero_add (n + 2))
      (by simp [L.sumAcc]) _ _
  dsimp only [mOneOf]
  rw [hL, hrel]
  congr 1

private theorem mOneOf_rel_b (F : Family cr β) {M n : Nat} (hN : F.adm n) (hN2 : F.adm (n + 2))
    (j : Nat) (hj1 : 1 ≤ j) (hj : j ≤ n + 1) (d1 : L cr β M (n + 2)) (u : F.Obj n) :
    mOneOf F hN (L.comp d1 (L.cdag n j (by omega))) u =
    mOneOf F hN2 d1 (F.act (L.cdag n j (by omega)) u) := by
  have hAdm : mFoldAdm [F] [n] := ⟨hN, trivial⟩
  have hc : MVecCdag (cr := cr) (β := β) 0 j (fs := [F]) (Ns₁ := [n]) (Ns₂ := [n + 2])
      (u, PUnit.unit) (F.act (L.cdag n (j - 0) (by omega)) u, PUnit.unit) :=
    MVecCdag.here (fs := []) (Ns := []) (by omega) (by omega) u PUnit.unit
  have hrel : mFoldOf [F] ⟨[n], hAdm,
        L.comp (L.castRight (Nat.zero_add (n + 2)).symm d1)
          (L.castLeft hc.sum.symm (L.cdag (L.sumAcc 0 [n]) j (by have := hc.bound; omega))),
        (u, PUnit.unit)⟩ =
      mFoldOf [F] ⟨[n + 2], hc.adm hAdm, L.castRight (Nat.zero_add (n + 2)).symm d1,
        (F.act (L.cdag n (j - 0) (by omega)) u, PUnit.unit)⟩ :=
    QuotMod.sound (MRel.rel_b (fs := [F]) (cr := cr) (β := β)
      (Ns₁ := [n]) (Ns₂ := [n + 2]) hAdm j hc (L.castRight (Nat.zero_add (n + 2)).symm d1))
  have hL : L.castRight (Nat.zero_add n).symm (L.comp d1 (L.cdag n j (by omega))) =
      L.comp (L.castRight (Nat.zero_add (n + 2)).symm d1)
        (L.castLeft hc.sum.symm (L.cdag (L.sumAcc 0 [n]) j (by have := hc.bound; omega))) := by
    have hsub : ∀ (X Y : Nat) (hX : X = n) (hY : Y = n + 2)
        (hs : X + 2 = Y) (hjn : j < n + 2) (hjx : j < X + 2),
        L.castRight hX.symm (L.comp d1 (L.cdag (cr := cr) (β := β) n j hjn)) =
        L.comp (L.castRight hY.symm d1) (L.castLeft hs (L.cdag (cr := cr) (β := β) X j hjx)) := by
      intro X Y hX hY hs hjn hjx
      subst hX; subst hY
      simp only [L.castLeft_rfl, L.castRight_rfl]
    exact hsub (L.sumAcc 0 [n]) (L.sumAcc 0 [n + 2]) (Nat.zero_add n) (Nat.zero_add (n + 2))
      (by simp [L.sumAcc]) _ _
  dsimp only [mOneOf]
  rw [hL, hrel]
  congr 1

private theorem mOneOf_rel_c (F : Family cr β) {M na : Nat} (hN : F.adm (na + 1))
    (d1 : L cr β M (na + 1)) (u : F.Obj (na + 1)) :
    mOneOf F hN (L.comp d1 (L.om (na + 1))) u =
    mOneOf F hN d1 (F.act (L.om (na + 1)) u) := by
  have hAdm : mFoldAdm [F] [na + 1] := ⟨hN, trivial⟩
  have hrel : mFoldOf [F] ⟨[na + 1], hAdm,
        L.comp (L.castRight (Nat.zero_add (na + 1)).symm d1) (L.om (L.sumAcc 0 [na + 1])),
        (u, PUnit.unit)⟩ =
      mFoldOf [F] ⟨[na + 1], hAdm,
        L.comp (L.castRight (Nat.zero_add (na + 1)).symm d1)
          (L.castLeft (by simp [L.sumAcc] : L.sumAcc (na + 1) [] = L.sumAcc 0 [na + 1])
            (L.castRight (by simp [L.sumAcc] : L.sumAcc (na + 1) [] + L.twoMul 0 = L.sumAcc 0 [na + 1])
              (L.cChainAt (na + 1) (na + 1) [] (L.cChainOk_le (na + 1) (na + 1) (by omega) [])))),
        (F.act (L.om (na + 1)) u, PUnit.unit)⟩ :=
    QuotMod.sound (MRel.rel_c (cr := cr) (β := β) (F := F) (rest := [])
      (N := M) (na := na) (rNs := []) hAdm hAdm
      (L.castRight (Nat.zero_add (na + 1)).symm d1) u PUnit.unit)
  have hL : L.castRight (Nat.zero_add (na + 1)).symm (L.comp d1 (L.om (na + 1))) =
      L.comp (L.castRight (Nat.zero_add (na + 1)).symm d1) (L.om (L.sumAcc 0 [na + 1])) := by
    have hsub : ∀ (X : Nat) (hX : X = na + 1),
        L.castRight hX.symm (L.comp d1 (L.om (na + 1))) =
        L.comp (L.castRight hX.symm d1) (L.om X) := by
      intro X hX; subst hX; rw [L.castRight_rfl, L.castRight_rfl]
    exact hsub (L.sumAcc 0 [na + 1]) (Nat.zero_add (na + 1))
  have hR : L.castRight (Nat.zero_add (na + 1)).symm d1 =
      L.comp (L.castRight (Nat.zero_add (na + 1)).symm d1)
        (L.castLeft (by simp [L.sumAcc]) (L.castRight (by simp [L.sumAcc])
          (L.cChainAt (na + 1) (na + 1) [] (L.cChainOk_le (na + 1) (na + 1) (by omega) [])))) := by
    have hsub : ∀ (X : Nat) (hX : X = na + 1) (h1 : L.sumAcc (na + 1) [] = X)
        (h2 : L.sumAcc (na + 1) [] + L.twoMul 0 = X),
        L.castRight hX.symm d1 =
        L.comp (L.castRight hX.symm d1) (L.castLeft h1 (L.castRight h2 (L.id (na + 1)))) := by
      intro X hX h1 h2; subst hX; simp only [L.castLeft_rfl, L.castRight_rfl, L.comp_id]
    exact hsub (L.sumAcc 0 [na + 1]) (Nat.zero_add (na + 1)) _ _
  dsimp only [mOneOf]
  rw [hL]
  refine hrel.trans ?_
  rw [← hR]

private theorem mOneOf_push_gen (F : Family cr β) {M N' N : Nat} (hN' : F.adm N') (hN : F.adm N)
    (g : Gen N' N) (d1 : L cr β M N') (u : F.Obj N) :
    mOneOf F hN' d1 (F.act (L.ofGen g) u) =
    mOneOf F hN (L.comp d1 (L.ofGen g)) u := by
  cases g with
  | c _ j hj =>
    cases j with
    | zero =>
      change mOneOf F hN' d1 (F.act (L.c N' 0 hj) u) = mOneOf F hN (L.comp d1 (L.c N' 0 hj)) u
      have hc1 : F.act (L.c N' 0 hj) u = F.act (L.c N' 1 (by omega)) (F.act (L.omInv (N' + 2)) u) := by
        rw [← F.act_comp, L.c1_omInv]
      rw [hc1, ← mOneOf_rel_a F hN hN' 1 (by omega) (by omega) d1 (F.act (L.omInv (N' + 2)) u)]
      have hc0 : L.c (cr := cr) (β := β) N' 1 (by omega) = L.comp (L.c N' 0 hj) (L.om (N' + 2)) :=
        (L.c0_om (cr := cr) (β := β) N').symm
      rw [hc0, ← L.comp_assoc, mOneOf_rel_c F (na := N' + 1) hN]
      have hom : F.act (L.om (N' + 2)) (F.act (L.omInv (N' + 2)) u) = u := by
        rw [← F.act_comp, L.om_omInv (N' + 2) (by omega), F.act_id]
      rw [hom]
    | succ j =>
      exact (mOneOf_rel_a F hN hN' (j + 1) (by omega) (by omega) d1 u).symm
  | cdag _ j hj =>
    cases j with
    | zero =>
      change mOneOf F hN' d1 (F.act (L.cdag N 0 hj) u) = mOneOf F hN (L.comp d1 (L.cdag N 0 hj)) u
      have hom : L.comp (L.omInv (cr := cr) (β := β) (N + 2)) (L.om (N + 2)) = L.id (N + 2) :=
        L.omInv_om (N + 2) (by omega)
      have hlhs : d1 = L.comp (L.comp d1 (L.omInv (N + 2))) (L.om (N + 2)) := by
        rw [L.comp_assoc, hom, L.comp_id]
      have hstep1 : mOneOf F hN' d1 (F.act (L.cdag N 0 hj) u) =
          mOneOf F hN' (L.comp (L.comp d1 (L.omInv (N + 2))) (L.om (N + 2))) (F.act (L.cdag N 0 hj) u) := by
        rw [← hlhs]
      rw [hstep1, mOneOf_rel_c F (na := N + 1) hN']
      have hom_cd : F.act (L.om (N + 2)) (F.act (L.cdag N 0 hj) u) =
          F.act (L.cdag N (N + 1) (by omega)) u := by
        rw [← F.act_comp, L.om_cdag0_eq_cdag_last]
      rw [hom_cd, ← mOneOf_rel_b F hN hN' (N + 1) (by omega) (by omega), L.comp_assoc]
      rw [← L.om_cdag0_eq_cdag_last, ← L.comp_assoc (L.omInv (N + 2)), hom, L.id_comp]
    | succ j =>
      exact (mOneOf_rel_b F hN hN' (j + 1) (by omega) (by omega) d1 u).symm

private theorem mOneOf_push_word (F : Family cr β) {M N' N : Nat} (hN' : F.adm N') (hN : F.adm N)
    (w : Word N' N) (d1 : L cr β M N') (u : F.Obj N) :
    mOneOf F hN' d1 (F.act (L.ofWord w) u) =
    mOneOf F hN (L.comp d1 (L.ofWord w)) u := by
  induction w generalizing M with
  | nil K =>
    change mOneOf F hN' d1 (F.act (L.id K) u) = mOneOf F hN (L.comp d1 (L.id K)) u
    rw [F.act_id, L.comp_id]
  | @cons A0 B0 C0 g w ih =>
    have hM : F.adm B0 := Family.adm_ofGen F hN' g
    change mOneOf F hN' d1 (F.act (L.comp (L.ofGen g) (L.ofWord w)) u) =
      mOneOf F hN (L.comp d1 (L.comp (L.ofGen g) (L.ofWord w))) u
    rw [F.act_comp, mOneOf_push_gen F hN' hM g d1 _, ← L.comp_assoc]
    exact ih hM hN (L.comp d1 (L.ofGen g)) u

private theorem mOneOf_push_diag (F : Family cr β) {M N' N : Nat} (hN' : F.adm N') (hN : F.adm N)
    (dp : L cr β N' N) (d1 : L cr β M N') (u : F.Obj N) :
    mOneOf F hN' d1 (F.act dp u) =
    mOneOf F hN (L.comp d1 dp) u := by
  have hAdm : mFoldAdm [F] [N] := ⟨hN, trivial⟩
  let φMap : RLinMap (L.rmod (cr := cr) (β := β) N' N) ((mFoldFusion [F]).rmod M) :=
    { toFun := fun d => mOneOf F hN' d1 (F.act d u)
      map_add := fun a b => by rw [F.act_add_left, mOneOf_add_vec]; rfl
      map_smul := fun r a => by rw [F.act_smul_left, mOneOf_smul_vec]; rfl }
  let ψMap : RLinMap (L.rmod (cr := cr) (β := β) N' N) ((mFoldFusion [F]).rmod M) :=
    { toFun := fun d => mOneOf F hN (L.comp d1 d) u
      map_add := fun a b => by
        change mOneOf F hN (L.comp d1 ((L.rmod N' N).add a b)) u = _
        dsimp only [mOneOf]
        rw [L.comp_add_right, castRight_add]
        exact QuotMod.sound (MRel.lin_diag_add (N := M) hAdm _ _ _)
      map_smul := fun r a => by
        change mOneOf F hN (L.comp d1 ((L.rmod N' N).smul r a)) u = _
        dsimp only [mOneOf]
        rw [L.comp_smul_right, castRight_smul]
        exact QuotMod.sound (MRel.lin_diag_smul (N := M) hAdm r _ _) }
  exact QuotMod.ext_of ((mFoldFusion [F]).rmod M) (φ := φMap) (ψ := ψMap)
    (fun w => mOneOf_push_word F hN' hN w d1 u) dp

private def mOneInvAt (F : Family cr β) (N : Nat) (hN : F.adm N) :
    RLinMap (F.rmod N) ((mFoldFusion [F]).rmod N) where
  toFun := fun u => mOneOf F hN (L.id N) u
  map_add := fun u₁ u₂ => mOneOf_add_vec F hN (L.id N) u₁ u₂
  map_smul := fun r u => mOneOf_smul_vec F hN r (L.id N) u

def mFoldFusion_one (F : Family cr β) : FamilyIso (mFoldFusion [F]) F where
  toHom :=
    { parity_eq := mFoldParity_one F
      map := fun _ => mOneToFun F _
      map_act := fun {N' N} _ _ d1 u =>
        QuotMod.ext_of (F.rmod N')
          (φ := RLinMap.comp (mOneToFun F N') ((mFoldFusion [F]).actLin d1))
          (ψ := RLinMap.comp (F.actLin d1) (mOneToFun F N))
          (fun g => by
            rcases g with ⟨Ns, hNs, diag, vec⟩
            cases Ns with
            | nil => exact False.elim hNs
            | cons N₁ Ns' =>
              cases Ns' with
              | nil =>
                rcases vec with ⟨u0, pu⟩
                cases pu
                change F.act (L.castRight (Nat.zero_add N₁) (L.comp d1 diag)) u0 =
                  F.act d1 (F.act (L.castRight (Nat.zero_add N₁) diag) u0)
                rw [← L.comp_castRight, F.act_comp]
              | cons _ _ => exact False.elim (by dsimp [mFoldAdm] at hNs; exact hNs.2)) u }
  invHom :=
    { parity_eq := (mFoldParity_one F).symm
      map := fun {N} hN => mOneInvAt F N hN
      map_act := fun {N' N} hN' hN d1 u => by
        change mOneOf F hN' (L.id N') (F.act d1 u) =
          (mFoldFusion [F]).act d1 (mOneOf F hN (L.id N) u)
        rw [mOneOf_push_diag F hN' hN d1 (L.id N') u, L.id_comp]
        change mOneOf F hN d1 u = mFoldOf [F] ⟨[N], ⟨hN, trivial⟩, L.comp d1 (L.castRight _ (L.id N)), (u, PUnit.unit)⟩
        rw [L.comp_castRight, L.comp_id]
        rfl }
  left_inv := fun {N} hN =>
    QuotMod.ext_of ((mFoldFusion [F]).rmod N)
      (φ := RLinMap.comp (mOneInvAt F N (Family.adm_cast (mFoldParity_one F) hN)) (mOneToFun F N))
      (ψ := { toFun := fun x => x, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl })
      (fun g => by
        rcases g with ⟨Ns, hNs, diag, vec⟩
        cases Ns with
        | nil => exact False.elim hNs
        | cons N₁ Ns' =>
          cases Ns' with
          | nil =>
            rcases vec with ⟨u, pu⟩
            cases pu
            have hN₁ : F.adm N₁ := hNs.1
            change mOneOf F (Family.adm_cast (mFoldParity_one F) hN) (L.id N) (F.act (L.castRight (Nat.zero_add N₁) diag) u) =
              mFoldOf [F] ⟨[N₁], hNs, diag, (u, PUnit.unit)⟩
            rw [mOneOf_push_diag F (Family.adm_cast (mFoldParity_one F) hN) hN₁ (L.castRight (Nat.zero_add N₁) diag) (L.id N) u, L.id_comp]
            dsimp only [mOneOf]
            congr 1; congr 1
            exact (L.castRight_castRight _ _ _).trans (L.castRight_rfl _)
          | cons _ _ => exact False.elim (by dsimp [mFoldAdm] at hNs; exact hNs.2))
  right_inv := fun {N} hN v => by
    change F.act (L.castRight (Nat.zero_add N) (L.castRight (Nat.zero_add N).symm (L.id N))) v = v
    rw [L.castRight_castRight, L.castRight_rfl, F.act_id]

/-! ### Step 3: Inductive snoc equivalence binFusion (mFoldFusion (F :: rest)) B ≃ mFoldFusion ((F :: rest) ++ [B]) -/

private structure SnocNsDecomp (fs : List (Family cr β)) (B : Family cr β) (Ns' : List Nat) where
  Ns : List Nat
  Nb : Nat
  hEq : Ns' = Ns ++ [Nb]
  hNs : mFoldAdm fs Ns
  hNb : B.adm Nb

private def snocNs : (fs : List (Family cr β)) → (B : Family cr β) → {Ns' : List Nat} →
    mFoldAdm (fs ++ [B]) Ns' → SnocNsDecomp fs B Ns'
  | [], _, [], h => False.elim h
  | [], _, [Nb], h => ⟨[], Nb, rfl, trivial, h.1⟩
  | [], _, _ :: _ :: _, h => False.elim (by dsimp [mFoldAdm] at h; exact h.2)
  | _ :: _, _, [], h => False.elim h
  | _ :: fs, B, N₁ :: _, h =>
    let s := snocNs fs B h.2
    ⟨N₁ :: s.Ns, s.Nb, congrArg (N₁ :: ·) s.hEq, ⟨h.1, s.hNs⟩, s.hNb⟩

private theorem snocNs_snoc {fs : List (Family cr β)} {B : Family cr β} {Ns : List Nat} {Nb : Nat}
    (h : mFoldAdm (fs ++ [B]) (Ns ++ [Nb])) :
    (snocNs fs B h).Ns = Ns ∧ (snocNs fs B h).Nb = Nb := by
  induction fs generalizing Ns with
  | nil =>
    cases Ns with
    | nil => exact ⟨rfl, rfl⟩
    | cons _ tail =>
      cases tail <;> exact False.elim (by dsimp [mFoldAdm] at h; exact h.2)
  | cons _ fs ih =>
    cases Ns with
    | nil =>
      cases fs <;> exact False.elim (by dsimp [mFoldAdm] at h; exact h.2)
    | cons N₁ Ns₁ =>
      have h' := ih h.2
      exact ⟨congrArg (N₁ :: ·) h'.1, h'.2⟩

private def snocVecSplit : (fs : List (Family cr β)) → (B : Family cr β) → {Ns' : List Nat} →
    (hNs' : mFoldAdm (fs ++ [B]) Ns') → MFamVec (fs ++ [B]) Ns' →
    MFamVec fs (snocNs fs B hNs').Ns × B.Obj (snocNs fs B hNs').Nb
  | [], _, [], h, _ => False.elim h
  | [], _, [_], _, (vB, _) => (PUnit.unit, vB)
  | [], _, _ :: _ :: _, h, _ => False.elim (by dsimp [mFoldAdm] at h; exact h.2)
  | _ :: _, _, [], h, _ => False.elim h
  | _ :: fs, B, _ :: _, h, (u, r) =>
    let p := snocVecSplit fs B h.2 r
    ((u, p.1), p.2)

private theorem snocVecSplit_snoc_heq : (fs : List (Family cr β)) → (B : Family cr β) → {Ns' : List Nat} →
    (hNs' : mFoldAdm (fs ++ [B]) Ns') → (v : MFamVec (fs ++ [B]) Ns') →
    HEq ((snocVecSplit fs B hNs' v).1.snoc (snocVecSplit fs B hNs' v).2) v
  | [], _, [], h, _ => False.elim h
  | [], _, [_], _, (_, pu) => by cases pu; exact HEq.rfl
  | [], _, _ :: _ :: _, h, _ => False.elim (by dsimp [mFoldAdm] at h; exact h.2)
  | _ :: _, _, [], h, _ => False.elim h
  | F :: fs, B, N₁ :: _, h, (u, r) => by
    have ih := snocVecSplit_snoc_heq fs B h.2 r
    have hEq := (snocNs fs B h.2).hEq
    change HEq (MFamVec.cons u ((snocVecSplit fs B h.2 r).1.snoc (snocVecSplit fs B h.2 r).2)) (u, r)
    have hsub : ∀ {L₁ L₂ : List Nat} (hL : L₁ = L₂) (x₁ : MFamVec (fs ++ [B]) L₁) (x₂ : MFamVec (fs ++ [B]) L₂),
        HEq x₁ x₂ → HEq (MFamVec.cons (F := F) (N := N₁) u x₁) (u, x₂) := by
      intro L₁ L₂ hL x₁ x₂ hx; subst hL; rw [eq_of_heq hx]; exact HEq.rfl
    exact hsub hEq.symm _ _ ih

private theorem snocVecSplit_of_snoc {fs : List (Family cr β)} {B : Family cr β} {Ns : List Nat} {Nb : Nat}
    (h : mFoldAdm (fs ++ [B]) (Ns ++ [Nb])) (vecA : MFamVec fs Ns) (vB : B.Obj Nb) :
    HEq (snocVecSplit fs B h (vecA.snoc vB)).1 vecA ∧
    HEq (snocVecSplit fs B h (vecA.snoc vB)).2 vB := by
  induction fs generalizing Ns with
  | nil =>
    cases Ns with
    | nil => exact ⟨HEq.rfl, HEq.rfl⟩
    | cons _ tail =>
      cases tail <;> exact False.elim (by dsimp [mFoldAdm] at h; exact h.2)
  | cons F fs ih =>
    cases Ns with
    | nil =>
      cases fs <;> exact False.elim (by dsimp [mFoldAdm] at h; exact h.2)
    | cons N₁ Ns₁ =>
      rcases vecA with ⟨u, r⟩
      have h' := ih h.2 r
      have hNsEq := (snocNs_snoc h.2).1
      have hpair : ∀ {L₁ L₂ : List Nat} (hL : L₁ = L₂) (x₁ : MFamVec fs L₁) (x₂ : MFamVec fs L₂),
          HEq x₁ x₂ → HEq (MFamVec.cons (F := F) (N := N₁) u x₁) (u, x₂) := by
        intro L₁ L₂ hL x₁ x₂ hx; subst hL; rw [eq_of_heq hx]; exact HEq.rfl
      exact ⟨hpair hNsEq _ _ h'.1, h'.2⟩

private def psiSnoc (fs : List (Family cr β)) (B : Family cr β) {N Nb : Nat} {Ns : List Nat}
    (hNs : mFoldAdm fs Ns) (hNb : B.adm Nb)
    (d : L cr β N (L.sumAcc 0 (Ns ++ [Nb]))) (vecA : MFamVec fs Ns) (vB : B.Obj Nb) :
    BinObj (mFoldFusion fs) B N :=
  binOf (mFoldFusion fs) B
    ⟨L.sumAcc 0 Ns, Nb, (mFoldAdm_parity hNs : (mFoldFusion fs).adm (L.sumAcc 0 Ns)), hNb,
      L.castRight (L.sumAcc_append 0 Ns [Nb] : L.sumAcc 0 (Ns ++ [Nb]) = L.sumAcc 0 Ns + Nb) d,
      mFoldOf fs ⟨Ns, hNs, L.id (L.sumAcc 0 Ns), vecA⟩, vB⟩

private theorem psiSnoc_congr {fs : List (Family cr β)} {B : Family cr β} {N : Nat}
    {Ns₁ Ns₂ : List Nat} {Nb₁ Nb₂ : Nat}
    (hNsEq : Ns₁ = Ns₂) (hNbEq : Nb₁ = Nb₂)
    (hNs₁ : mFoldAdm fs Ns₁) (hNb₁ : B.adm Nb₁)
    (hNs₂ : mFoldAdm fs Ns₂) (hNb₂ : B.adm Nb₂)
    (d₁ : L cr β N (L.sumAcc 0 (Ns₁ ++ [Nb₁]))) (d₂ : L cr β N (L.sumAcc 0 (Ns₂ ++ [Nb₂])))
    (hd : HEq d₁ d₂)
    (vec₁ : MFamVec fs Ns₁) (vec₂ : MFamVec fs Ns₂) (hvec : HEq vec₁ vec₂)
    (v₁ : B.Obj Nb₁) (v₂ : B.Obj Nb₂) (hv : HEq v₁ v₂) :
    psiSnoc fs B hNs₁ hNb₁ d₁ vec₁ v₁ = psiSnoc fs B hNs₂ hNb₂ d₂ vec₂ v₂ := by
  subst hNsEq; subst hNbEq
  rw [eq_of_heq hd, eq_of_heq hvec, eq_of_heq hv]

private def psiGen (fs : List (Family cr β)) (B : Family cr β) {N : Nat} (g : MGen (fs ++ [B]) N) :
    BinObj (mFoldFusion fs) B N :=
  let s := snocNs fs B g.hNs
  let p := snocVecSplit fs B g.hNs g.vec
  psiSnoc fs B s.hNs s.hNb (L.castRight (congrArg (L.sumAcc 0) s.hEq) g.diag) p.1 p.2

private theorem psiGen_snoc (fs : List (Family cr β)) (B : Family cr β) {N Nb : Nat} {Ns : List Nat}
    (hNs : mFoldAdm fs Ns) (hNb : B.adm Nb)
    (d : L cr β N (L.sumAcc 0 (Ns ++ [Nb]))) (vecA : MFamVec fs Ns) (vB : B.Obj Nb) :
    psiGen fs B ⟨Ns ++ [Nb], mFoldAdm_snoc hNs hNb, d, vecA.snoc vB⟩ =
    psiSnoc fs B hNs hNb d vecA vB := by
  dsimp only [psiGen]
  have h1 := snocNs_snoc (mFoldAdm_snoc hNs hNb)
  have h2 := snocVecSplit_of_snoc (mFoldAdm_snoc hNs hNb) vecA vB
  exact psiSnoc_congr h1.1 h1.2 _ _ hNs hNb _ d (L.castRight_heq _ _) _ vecA h2.1 _ vB h2.2

private theorem mVecAdd_snoc_cases : (fs : List (Family cr β)) → (B : Family cr β) → {Ns' : List Nat} →
    (hNs' : mFoldAdm (fs ++ [B]) Ns') → {v₁ v₂ v₃ : MFamVec (fs ++ [B]) Ns'} →
    MVecAdd v₁ v₂ v₃ →
    let p₁ := snocVecSplit fs B hNs' v₁
    let p₂ := snocVecSplit fs B hNs' v₂
    let p₃ := snocVecSplit fs B hNs' v₃
    (MVecAdd p₁.1 p₂.1 p₃.1 ∧ p₁.2 = p₃.2 ∧ p₂.2 = p₃.2) ∨
    (p₁.1 = p₃.1 ∧ p₂.1 = p₃.1 ∧ p₃.2 = (B.rmod (snocNs fs B hNs').Nb).add p₁.2 p₂.2)
  | [], _, [], h, _, _, _, _ => False.elim h
  | [], _, [_], _, _, _, _, hadd => by
    cases hadd with
    | here u₁ u₂ rest =>
      cases rest
      exact Or.inr ⟨rfl, rfl, rfl⟩
    | there u h => cases h
  | [], _, _ :: _ :: _, h, _, _, _, _ => False.elim h.2
  | _ :: _, _, [], h, _, _, _, _ => False.elim h
  | F :: fs, B, N₁ :: rest', h, _, _, _, hadd => by
    cases hadd with
    | here u₁ u₂ r =>
      exact Or.inl ⟨MVecAdd.here u₁ u₂ (snocVecSplit fs B h.2 r).1, rfl, rfl⟩
    | there u hSub =>
      rcases mVecAdd_snoc_cases fs B h.2 hSub with ⟨ha, hb1, hb2⟩ | ⟨ha1, ha2, hb⟩
      · exact Or.inl ⟨MVecAdd.there u ha, hb1, hb2⟩
      · exact Or.inr ⟨congrArg (u, ·) ha1, congrArg (u, ·) ha2, hb⟩

private theorem mVecSmul_snoc_cases : (fs : List (Family cr β)) → (B : Family cr β) → {Ns' : List Nat} →
    (hNs' : mFoldAdm (fs ++ [B]) Ns') → (r : R) → {v₁ v₂ : MFamVec (fs ++ [B]) Ns'} →
    MVecSmul r v₁ v₂ →
    let p₁ := snocVecSplit fs B hNs' v₁
    let p₂ := snocVecSplit fs B hNs' v₂
    (MVecSmul r p₁.1 p₂.1 ∧ p₁.2 = p₂.2) ∨
    (p₁.1 = p₂.1 ∧ p₂.2 = (B.rmod (snocNs fs B hNs').Nb).smul r p₁.2)
  | [], _, [], h, _, _, _, _ => False.elim h
  | [], _, [_], _, r, _, _, hsmul => by
    cases hsmul with
    | here u rest =>
      cases rest
      exact Or.inr ⟨rfl, rfl⟩
    | there u h => cases h
  | [], _, _ :: _ :: _, h, _, _, _, _ => False.elim h.2
  | _ :: _, _, [], h, _, _, _, _ => False.elim h
  | F :: fs, B, N₁ :: rest', h, r, _, _, hsmul => by
    cases hsmul with
    | here u rest =>
      exact Or.inl ⟨MVecSmul.here u (snocVecSplit fs B h.2 rest).1, rfl⟩
    | there u hSub =>
      rcases mVecSmul_snoc_cases fs B h.2 r hSub with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inl ⟨MVecSmul.there u ha, hb⟩
      · exact Or.inr ⟨congrArg (u, ·) ha, hb⟩

private theorem mVecC_snoc_cases : (fs : List (Family cr β)) → (B : Family cr β) → {off j : Nat} →
    {Ns₁' Ns₂' : List Nat} → (hNs₁' : mFoldAdm (fs ++ [B]) Ns₁') →
    {v₁ : MFamVec (fs ++ [B]) Ns₁'} → {v₂ : MFamVec (fs ++ [B]) Ns₂'} →
    (hc : MVecC off j v₁ v₂) →
    let s₁ := snocNs fs B hNs₁'
    let s₂ := snocNs fs B (hc.adm hNs₁')
    let p₁ := snocVecSplit fs B hNs₁' v₁
    let p₂ := snocVecSplit fs B (hc.adm hNs₁') v₂
    (s₁.Nb = s₂.Nb ∧ MVecC off j p₁.1 p₂.1 ∧ HEq p₁.2 p₂.2) ∨
    (∃ (nb : Nat) (_hNsEq : s₁.Ns = s₂.Ns) (_hNb1 : s₁.Nb = nb + 2) (hNb2 : s₂.Nb = nb)
       (jb : Nat) (_hjb1 : 1 ≤ jb) (hjb : jb ≤ nb + 1) (v0 : B.Obj (nb + 2)),
       j = jb + L.sumAcc off s₁.Ns ∧ HEq p₁.1 p₂.1 ∧
       HEq v0 p₁.2 ∧ HEq (B.act (L.c nb jb (by omega)) v0) p₂.2)
  | [], _, _, _, [], _, _, _, _, hc => by cases hc
  | [], B, off, j, [_], _, hNs₁', _, _, hc => by
    cases hc with
    | here hj1 hj u rest =>
      cases rest
      refine Or.inr ⟨_, rfl, rfl, rfl, j - off, by omega, by omega, u, ?_, HEq.rfl, HEq.rfl, ?_⟩
      · dsimp only [snocNs, L.sumAcc]; omega
      · change HEq (B.act (L.c _ (j - off) _) u) (B.act (L.c _ (j - off) _) u)
        exact HEq.rfl
    | there _ h => cases h
  | [], _, _, _, _ :: _ :: _, _, hNs₁', _, _, _ => False.elim (by dsimp [mFoldAdm] at hNs₁'; exact hNs₁'.2)
  | _ :: _, _, _, _, [], _, hNs₁', _, _, _ => False.elim hNs₁'
  | F :: fs, B, off, j, N₁ :: rest₁', _, hNs₁', _, _, hc => by
    cases hc with
    | @here _ _ _ _ n Ns hj1 hj u r₁ =>
      refine Or.inl ⟨rfl, ?_, HEq.rfl⟩
      exact MVecC.here hj1 hj u (snocVecSplit fs B hNs₁'.2 r₁).1
    | @there _ _ _ _ _ _ _ u r₁ r₂ hcSub =>
      rcases mVecC_snoc_cases fs B hNs₁'.2 hcSub with
        ⟨hNb, hcA, hB⟩ | ⟨nb, hNsEq, hNb1, hNb2, jb, hjb1, hjb, v0, hjEq, hp1, hv0, hvAct⟩
      · exact Or.inl ⟨hNb, MVecC.there u hcA, hB⟩
      · refine Or.inr ⟨nb, congrArg (N₁ :: ·) hNsEq, hNb1, hNb2, jb, hjb1, hjb, v0, hjEq, ?_, hv0, hvAct⟩
        have hsub : ∀ {L₁ L₂ : List Nat} (hL : L₁ = L₂) (x₁ : MFamVec fs L₁) (x₂ : MFamVec fs L₂),
            HEq x₁ x₂ → HEq (u, x₁) (u, x₂) := by
          intro L₁ L₂ hL x₁ x₂ hx; subst hL; rw [eq_of_heq hx]
        exact hsub hNsEq _ _ hp1

private theorem mVecCdag_snoc_cases : (fs : List (Family cr β)) → (B : Family cr β) → {off j : Nat} →
    {Ns₁' Ns₂' : List Nat} → (hNs₁' : mFoldAdm (fs ++ [B]) Ns₁') →
    {v₁ : MFamVec (fs ++ [B]) Ns₁'} → {v₂ : MFamVec (fs ++ [B]) Ns₂'} →
    (hc : MVecCdag off j v₁ v₂) →
    let s₁ := snocNs fs B hNs₁'
    let s₂ := snocNs fs B (hc.adm hNs₁')
    let p₁ := snocVecSplit fs B hNs₁' v₁
    let p₂ := snocVecSplit fs B (hc.adm hNs₁') v₂
    (s₁.Nb = s₂.Nb ∧ MVecCdag off j p₁.1 p₂.1 ∧ HEq p₁.2 p₂.2) ∨
    (∃ (nb : Nat) (_hNsEq : s₁.Ns = s₂.Ns) (_hNb1 : s₁.Nb = nb) (hNb2 : s₂.Nb = nb + 2)
       (jb : Nat) (_hjb1 : 1 ≤ jb) (hjb : jb ≤ nb + 1) (v0 : B.Obj nb),
       j = jb + L.sumAcc off s₁.Ns ∧ HEq p₁.1 p₂.1 ∧
       HEq v0 p₁.2 ∧ HEq (B.act (L.cdag nb jb (by omega)) v0) p₂.2)
  | [], _, _, _, [], _, _, _, _, hc => by cases hc
  | [], B, off, j, [nb], _, hNs₁', _, _, hc => by
    cases hc with
    | here hj1 hj u rest =>
      cases rest
      refine Or.inr ⟨nb, rfl, rfl, rfl, j - off, by omega, by omega, u, ?_, HEq.rfl, HEq.rfl, ?_⟩
      · dsimp only [snocNs, L.sumAcc]; omega
      · change HEq (B.act (L.cdag nb (j - off) _) u) (B.act (L.cdag nb (j - off) _) u)
        exact HEq.rfl
    | there _ h => cases h
  | [], _, _, _, _ :: _ :: _, _, hNs₁', _, _, _ => False.elim (by dsimp [mFoldAdm] at hNs₁'; exact hNs₁'.2)
  | _ :: _, _, _, _, [], _, hNs₁', _, _, _ => False.elim hNs₁'
  | F :: fs, B, off, j, N₁ :: rest₁', _, hNs₁', _, _, hc => by
    cases hc with
    | @here _ _ _ _ n Ns hj1 hj u r₁ =>
      refine Or.inl ⟨rfl, ?_, HEq.rfl⟩
      exact MVecCdag.here hj1 hj u (snocVecSplit fs B hNs₁'.2 r₁).1
    | @there _ _ _ _ _ _ _ u r₁ r₂ hcSub =>
      rcases mVecCdag_snoc_cases fs B hNs₁'.2 hcSub with
        ⟨hNb, hcA, hB⟩ | ⟨nb, hNsEq, hNb1, hNb2, jb, hjb1, hjb, v0, hjEq, hp1, hv0, hvAct⟩
      · exact Or.inl ⟨hNb, MVecCdag.there u hcA, hB⟩
      · refine Or.inr ⟨nb, congrArg (N₁ :: ·) hNsEq, hNb1, hNb2, jb, hjb1, hjb, v0, hjEq, ?_, hv0, hvAct⟩
        have hsub : ∀ {L₁ L₂ : List Nat} (hL : L₁ = L₂) (x₁ : MFamVec fs L₁) (x₂ : MFamVec fs L₂),
            HEq x₁ x₂ → HEq (u, x₁) (u, x₂) := by
          intro L₁ L₂ hL x₁ x₂ hx; subst hL; rw [eq_of_heq hx]
        exact hsub hNsEq _ _ hp1

private def phiToFun (fs : List (Family cr β)) (B : Family cr β) (N : Nat) :
    RLinMap (QuotMod.rmod (cr := cr) (α := BinGen (mFoldFusion fs) B N) (rel := BinRel (mFoldFusion fs) B N))
      (QuotMod.rmod (cr := cr) (α := MGen (fs ++ [B]) N) (rel := MRel (fs ++ [B]) N)) :=
  QuotMod.lift QuotMod.rmod
    (fun g : BinGen (mFoldFusion fs) B N => (snocPullM fs B g.hNb g.diag g.v).toFun g.u)
    (by
      intro x y hrel
      cases hrel with
      | lin_diag_add hNa hNb d1 d2 u v =>
        exact snocPullM_add_diag fs B hNb d1 d2 v u
      | lin_diag_smul hNa hNb r d1 u v =>
        exact snocPullM_smul_diag fs B hNb r d1 v u
      | lin_u_add hNa hNb d1 u₁ u₂ v =>
        exact (snocPullM fs B hNb d1 v).map_add u₁ u₂
      | lin_u_smul hNa hNb r d1 u v =>
        exact (snocPullM fs B hNb d1 v).map_smul r u
      | lin_v_add hNa hNb d1 u v₁ v₂ =>
        exact snocPullM_add_uB fs B hNb d1 v₁ v₂ u
      | lin_v_smul hNa hNb r d1 u v =>
        exact snocPullM_smul_uB fs B hNb r d1 v u
      | rel_a hNa hNa' hNb j hj1 hj d1 u v =>
        exact snocPullM_rel_a fs B hNb j hj1 hj d1 u v
      | rel_b hNa hNb hNb' j hj1 hj d1 u v =>
        exact snocPullM_rel_b fs B hNb hNb' j hj1 hj d1 u v
      | rel_c hNa hNa' hNb j hj1 hj d1 u v =>
        exact snocPullM_rel_c fs B hNb j hj1 hj d1 u v
      | rel_d hNa hNb hNb' j hj1 hj d1 u v =>
        exact snocPullM_rel_d fs B hNb hNb' j hj1 hj d1 u v
      | rel_e hNa hNb hNb' d1 u v =>
        exact snocPullM_rel_e fs B hNb hNb' d1 u v)

private def phiHom (fs : List (Family cr β)) (B : Family cr β) :
    FamilyHom (binFusion (mFoldFusion fs) B) (mFoldFusion (fs ++ [B])) where
  parity_eq := (mFoldParity_snoc fs B).symm
  map := fun _ => phiToFun fs B _
  map_act := fun {N' N} _ _ d1 x =>
    QuotMod.ext_of ((mFoldFusion (fs ++ [B])).rmod N')
      (φ := RLinMap.comp (phiToFun fs B N') ((binFusion (mFoldFusion fs) B).actLin d1))
      (ψ := RLinMap.comp ((mFoldFusion (fs ++ [B])).actLin d1) (phiToFun fs B N))
      (fun g => snocPullM_comp_left fs B g.hNb d1 g.diag g.v g.u) x

private theorem psiSnoc_lin_vec_add (F : Family cr β) (rest : List (Family cr β)) (B : Family cr β)
    {N Nb : Nat} {Ns : List Nat} (hNs : mFoldAdm (F :: rest) Ns) (hNb : B.adm Nb)
    (d1 : L cr β N (L.sumAcc 0 (Ns ++ [Nb])))
    {v₁ v₂ v₃ : MFamVec (F :: rest) Ns} (hadd : MVecAdd v₁ v₂ v₃) (vB : B.Obj Nb) :
    psiSnoc (F :: rest) B hNs hNb d1 v₃ vB =
    QuotMod.rmod.add (psiSnoc (F :: rest) B hNs hNb d1 v₁ vB) (psiSnoc (F :: rest) B hNs hNb d1 v₂ vB) := by
  dsimp only [psiSnoc]
  have hM : mFoldOf (F :: rest) ⟨Ns, hNs, L.id (L.sumAcc 0 Ns), v₃⟩ =
      QuotMod.rmod.add (mFoldOf (F :: rest) ⟨Ns, hNs, L.id (L.sumAcc 0 Ns), v₁⟩)
        (mFoldOf (F :: rest) ⟨Ns, hNs, L.id (L.sumAcc 0 Ns), v₂⟩) :=
    QuotMod.sound (MRel.lin_vec_add hNs _ hadd)
  rw [hM]
  exact QuotMod.sound (BinRel.lin_u_add (A := mFoldFusion (F :: rest)) (B := B)
    (mFoldAdm_parity hNs) hNb _ _ _ vB)

private theorem psiSnoc_lin_vec_smul (F : Family cr β) (rest : List (Family cr β)) (B : Family cr β)
    {N Nb : Nat} {Ns : List Nat} (hNs : mFoldAdm (F :: rest) Ns) (hNb : B.adm Nb)
    (r : R) (d1 : L cr β N (L.sumAcc 0 (Ns ++ [Nb])))
    {v₁ v₂ : MFamVec (F :: rest) Ns} (hsmul : MVecSmul r v₁ v₂) (vB : B.Obj Nb) :
    psiSnoc (F :: rest) B hNs hNb d1 v₂ vB =
    QuotMod.rmod.smul r (psiSnoc (F :: rest) B hNs hNb d1 v₁ vB) := by
  dsimp only [psiSnoc]
  have hM : mFoldOf (F :: rest) ⟨Ns, hNs, L.id (L.sumAcc 0 Ns), v₂⟩ =
      QuotMod.rmod.smul r (mFoldOf (F :: rest) ⟨Ns, hNs, L.id (L.sumAcc 0 Ns), v₁⟩) :=
    QuotMod.sound (MRel.lin_vec_smul hNs r _ hsmul)
  rw [hM]
  exact QuotMod.sound (BinRel.lin_u_smul (A := mFoldFusion (F :: rest)) (B := B)
    (mFoldAdm_parity hNs) hNb r _ _ vB)

private def psiToFun (F : Family cr β) (rest : List (Family cr β)) (B : Family cr β) (N : Nat) :
    RLinMap (QuotMod.rmod (cr := cr) (α := MGen ((F :: rest) ++ [B]) N) (rel := MRel ((F :: rest) ++ [B]) N))
      (QuotMod.rmod (cr := cr) (α := BinGen (mFoldFusion (F :: rest)) B N) (rel := BinRel (mFoldFusion (F :: rest)) B N)) :=
  QuotMod.lift QuotMod.rmod (psiGen (F :: rest) B) (by
    intro x y hrel
    cases hrel with
    | lin_diag_add hNs d1 d2 vec =>
      dsimp only [QuotMod.evalExpr, psiGen, psiSnoc]
      rw [castRight_add, castRight_add]
      exact QuotMod.sound (BinRel.lin_diag_add _ _ _ _ _ _)
    | lin_diag_smul hNs r d1 vec =>
      dsimp only [QuotMod.evalExpr, psiGen, psiSnoc]
      rw [castRight_smul, castRight_smul]
      exact QuotMod.sound (BinRel.lin_diag_smul _ _ r _ _ _)
    | lin_vec_add hNs d1 hadd =>
      dsimp only [QuotMod.evalExpr, psiGen]
      rcases mVecAdd_snoc_cases (F :: rest) B hNs hadd with ⟨ha, hb1, hb2⟩ | ⟨ha1, ha2, hb⟩
      · rw [hb1, hb2]
        exact psiSnoc_lin_vec_add F rest B _ _ _ ha _
      · dsimp only [psiSnoc]
        rw [ha1, ha2, hb]
        exact QuotMod.sound (BinRel.lin_v_add _ _ _ _ _ _)
    | lin_vec_smul hNs r d1 hsmul =>
      dsimp only [QuotMod.evalExpr, psiGen]
      rcases mVecSmul_snoc_cases (F :: rest) B hNs r hsmul with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [hb]
        exact psiSnoc_lin_vec_smul F rest B _ _ r _ ha _
      · dsimp only [psiSnoc]
        rw [ha, hb]
        exact QuotMod.sound (BinRel.lin_v_smul _ _ r _ _ _)
    | @rel_a _ _ Ns₁' Ns₂' hNs₁' v₁' v₂' j hc d1 =>
      dsimp only [QuotMod.evalExpr, psiGen]
      rcases mVecC_snoc_cases (F :: rest) B hNs₁' hc with
        ⟨hNb, hcA, hvB⟩ | ⟨nb, hNsEq, hNb1, hNb2, jb, hjb1, hjb, v0, hjEq, hvA, hv0, hvAct⟩
      · have hsub : ∀ (Nb₁ Nb₂ : Nat) (hNbEq : Nb₁ = Nb₂)
            (Ns₁ Ns₂ : List Nat) (hNs₁ : mFoldAdm (F :: rest) Ns₁) (hNs₂ : mFoldAdm (F :: rest) Ns₂)
            (hNb₁ : B.adm Nb₁) (hNb₂ : B.adm Nb₂)
            (hEq₁ : Ns₁' = Ns₁ ++ [Nb₁]) (hEq₂ : Ns₂' = Ns₂ ++ [Nb₂])
            (vec₁ : MFamVec (F :: rest) Ns₁) (vec₂ : MFamVec (F :: rest) Ns₂)
            (hcA' : MVecC 0 j vec₁ vec₂)
            (vb₁ : B.Obj Nb₁) (vb₂ : B.Obj Nb₂) (hvb : HEq vb₁ vb₂),
            psiSnoc (F :: rest) B hNs₁ hNb₁
              (L.castRight (by rw [hEq₁]) (L.comp d1 (L.castRight hc.sum.symm
                (L.c (L.sumAcc 0 Ns₂') j (by have := hc.bound; omega))))) vec₁ vb₁ =
            psiSnoc (F :: rest) B hNs₂ hNb₂ (L.castRight (by rw [hEq₂]) d1) vec₂ vb₂ := by
          intro Nb₁ Nb₂ hNbEq Ns₁ Ns₂ hNs₁ hNs₂ hNb₁ hNb₂ hEq₁ hEq₂ vec₁ vec₂ hcA' vb₁ vb₂ hvb
          subst hNbEq; subst hEq₁; subst hEq₂
          rw [eq_of_heq hvb]
          dsimp only [psiSnoc]
          have hna : L.sumAcc 0 Ns₁ = L.sumAcc 0 Ns₂ + 2 := hcA'.sum
          have hbnd := hcA'.bound
          have hd1_eq : L.castRight (L.sumAcc_append 0 Ns₁ [Nb₁])
              (L.castRight rfl (L.comp d1 (L.castRight hc.sum.symm
                (L.c (L.sumAcc 0 (Ns₂ ++ [Nb₁])) j (by have := hc.bound; omega))))) =
              L.comp (L.castRight (L.sumAcc_append 0 Ns₂ [Nb₁]) d1)
                (L.castRight (by omega : L.sumAcc 0 Ns₂ + Nb₁ + 2 = L.sumAcc 0 Ns₁ + Nb₁)
                  (L.c (L.sumAcc 0 Ns₂ + Nb₁) j (by omega))) := by
            have hS1 : L.sumAcc 0 (Ns₁ ++ [Nb₁]) = L.sumAcc 0 Ns₁ + Nb₁ := L.sumAcc_append 0 Ns₁ [Nb₁]
            have hS2 : L.sumAcc 0 (Ns₂ ++ [Nb₁]) = L.sumAcc 0 Ns₂ + Nb₁ := L.sumAcc_append 0 Ns₂ [Nb₁]
            apply eq_of_heq
            refine HEq.trans (L.castRight_heq _ _) (HEq.trans (L.castRight_heq _ _) ?_)
            refine L.comp_heq rfl hS2 (by omega) _ _ _ _ (L.castRight_heq _ _).symm ?_
            refine HEq.trans (L.castRight_heq _ _) (HEq.trans ?_ (L.castRight_heq _ _).symm)
            exact L.c_heq hS2 _ _
          rw [hd1_eq]
          have hna2 : (mFoldFusion (F :: rest)).adm (L.sumAcc 0 Ns₂ + 2) := hna ▸ mFoldAdm_parity hNs₁
          have ha := bin_rel_a (mFoldFusion (F :: rest)) B hna2 (mFoldAdm_parity hNs₂) hNb₁ j hbnd.1 hbnd.2
            (L.castRight (L.sumAcc_append 0 Ns₂ [Nb₁]) d1)
            (mFoldOf (F :: rest) ⟨Ns₁, hNs₁, L.castRight hna.symm (L.id (L.sumAcc 0 Ns₂ + 2)), vec₁⟩) vb₂
          have hcast_u : binOf (mFoldFusion (F :: rest)) B
              ⟨L.sumAcc 0 Ns₁, Nb₁, mFoldAdm_parity hNs₁, hNb₁,
                L.comp (L.castRight (L.sumAcc_append 0 Ns₂ [Nb₁]) d1)
                  (L.castRight (by omega : L.sumAcc 0 Ns₂ + Nb₁ + 2 = L.sumAcc 0 Ns₁ + Nb₁)
                    (L.c (L.sumAcc 0 Ns₂ + Nb₁) j (by omega))),
                mFoldOf (F :: rest) ⟨Ns₁, hNs₁, L.id (L.sumAcc 0 Ns₁), vec₁⟩, vb₂⟩ =
              binOf (mFoldFusion (F :: rest)) B
              ⟨L.sumAcc 0 Ns₂ + 2, Nb₁, hna2, hNb₁,
                L.comp (L.castRight (L.sumAcc_append 0 Ns₂ [Nb₁]) d1)
                  (L.castRight (by omega : L.sumAcc 0 Ns₂ + Nb₁ + 2 = L.sumAcc 0 Ns₂ + 2 + Nb₁)
                    (L.c (L.sumAcc 0 Ns₂ + Nb₁) j (by omega))),
                mFoldOf (F :: rest) ⟨Ns₁, hNs₁, L.castRight hna.symm (L.id (L.sumAcc 0 Ns₂ + 2)), vec₁⟩, vb₂⟩ := by
            have hsubA : ∀ (A1 A2 : Nat) (hA : A1 = A2) (hA1 : (mFoldFusion (F :: rest)).adm A1)
                (hA2 : (mFoldFusion (F :: rest)).adm A2)
                (dx : L cr β N (A1 + Nb₁)) (dy : L cr β N (A2 + Nb₁)) (hdx : HEq dx dy)
                (ux : (mFoldFusion (F :: rest)).Obj A1) (uy : (mFoldFusion (F :: rest)).Obj A2) (hux : HEq ux uy),
                binOf (mFoldFusion (F :: rest)) B ⟨A1, Nb₁, hA1, hNb₁, dx, ux, vb₂⟩ =
                binOf (mFoldFusion (F :: rest)) B ⟨A2, Nb₁, hA2, hNb₁, dy, uy, vb₂⟩ := by
              intro A1 A2 hA hA1 hA2 dx dy hdx ux uy hux
              subst hA; rw [eq_of_heq hdx, eq_of_heq hux]
            refine hsubA (L.sumAcc 0 Ns₁) (L.sumAcc 0 Ns₂ + 2) hna _ _ _ _ ?_ _ _ ?_
            · refine L.comp_heq rfl rfl (by omega) _ _ _ _ HEq.rfl ?_
              exact (L.castRight_heq _ _).trans (L.castRight_heq _ _).symm
            · have hid : HEq (L.id (cr := cr) (β := β) (L.sumAcc 0 Ns₁)) (L.id (cr := cr) (β := β) (L.sumAcc 0 Ns₂ + 2)) := by
                have h : ∀ a b : Nat, a = b → HEq (L.id (cr := cr) (β := β) a) (L.id (cr := cr) (β := β) b) := by
                  intro a b hab; subst hab; exact HEq.rfl
                exact h _ _ hna
              have hm_heq : HEq (mFoldOf (F :: rest) ⟨Ns₁, hNs₁, L.id (L.sumAcc 0 Ns₁), vec₁⟩)
                  (mFoldOf (F :: rest) ⟨Ns₁, hNs₁, L.castRight hna.symm (L.id (L.sumAcc 0 Ns₂ + 2)), vec₁⟩) := by
                congr 1; congr 1
                exact HEq.trans hid (L.castRight_heq _ _).symm
              exact hm_heq
          rw [hcast_u, ha]
          congr 1; congr 1
          change mFoldOf (F :: rest) ⟨Ns₁, hNs₁, L.comp (L.c (L.sumAcc 0 Ns₂) j _) (L.castRight hna.symm (L.id (L.sumAcc 0 Ns₂ + 2))), vec₁⟩ =
            mFoldOf (F :: rest) ⟨Ns₂, hNs₂, L.id (L.sumAcc 0 Ns₂), vec₂⟩
          have hrelM : mFoldOf (F :: rest) ⟨Ns₁, hNs₁,
              L.comp (L.id (L.sumAcc 0 Ns₂)) (L.castRight hcA'.sum.symm (L.c (L.sumAcc 0 Ns₂) j (by omega))), vec₁⟩ =
              mFoldOf (F :: rest) ⟨Ns₂, hcA'.adm hNs₁, L.id (L.sumAcc 0 Ns₂), vec₂⟩ :=
            QuotMod.sound (MRel.rel_a hNs₁ j hcA' (L.id (L.sumAcc 0 Ns₂)))
          rw [← hrelM]
          congr 1; congr 1
          rw [L.comp_castRight, L.comp_id, L.id_comp]
        exact hsub _ _ hNb _ _ _ _ _ _ (snocNs (F :: rest) B hNs₁').hEq
          (snocNs (F :: rest) B (hc.adm hNs₁')).hEq _ _ hcA _ _ hvB
      · have hsub : ∀ (Nb₁ Nb₂ : Nat) (hNb1' : Nb₁ = nb + 2) (hNb2' : Nb₂ = nb)
            (Ns₁ Ns₂ : List Nat) (hNsEq' : Ns₁ = Ns₂)
            (hNs₁ : mFoldAdm (F :: rest) Ns₁) (hNs₂ : mFoldAdm (F :: rest) Ns₂)
            (hNb₁ : B.adm Nb₁) (hNb₂ : B.adm Nb₂)
            (hEq₁ : Ns₁' = Ns₁ ++ [Nb₁]) (hEq₂ : Ns₂' = Ns₂ ++ [Nb₂])
            (vec₁ : MFamVec (F :: rest) Ns₁) (vec₂ : MFamVec (F :: rest) Ns₂) (hvec : HEq vec₁ vec₂)
            (vb₁ : B.Obj Nb₁) (vb₂ : B.Obj Nb₂) (hvb1 : HEq v0 vb₁) (hvb2 : HEq (B.act (L.c nb jb (by omega)) v0) vb₂),
            psiSnoc (F :: rest) B hNs₁ hNb₁
              (L.castRight (by rw [hEq₁]) (L.comp d1 (L.castRight hc.sum.symm
                (L.c (L.sumAcc 0 Ns₂') j (by have := hc.bound; omega))))) vec₁ vb₁ =
            psiSnoc (F :: rest) B hNs₂ hNb₂ (L.castRight (by rw [hEq₂]) d1) vec₂ vb₂ := by
          intro Nb₁ Nb₂ hNb1' hNb2' Ns₁ Ns₂ hNsEq' hNs₁ hNs₂ hNb₁ hNb₂ hEq₁ hEq₂ vec₁ vec₂ hvec vb₁ vb₂ hvb1 hvb2
          subst Nb₁; subst Nb₂; subst hNsEq'; subst hEq₁; subst hEq₂
          rw [eq_of_heq hvec, ← eq_of_heq hvb1, ← eq_of_heq hvb2]
          dsimp only [psiSnoc]
          have hd_eq : L.castRight (L.sumAcc_append 0 Ns₁ [nb + 2])
              (L.castRight rfl (L.comp d1 (L.castRight hc.sum.symm
                (L.c (L.sumAcc 0 (Ns₁ ++ [nb])) j (by have := hc.bound; omega))))) =
              L.comp (L.castRight (L.sumAcc_append 0 Ns₁ [nb]) d1)
                (L.c (L.sumAcc 0 Ns₁ + nb) (jb + L.sumAcc 0 Ns₁) (by omega)) := by
            have hS1 : L.sumAcc 0 (Ns₁ ++ [nb]) = L.sumAcc 0 Ns₁ + nb := L.sumAcc_append 0 Ns₁ [nb]
            have hS2 : L.sumAcc 0 (Ns₁ ++ [nb + 2]) = L.sumAcc 0 Ns₁ + nb + 2 := by
              rw [L.sumAcc_append]; simp [L.sumAcc]; omega
            apply eq_of_heq
            refine HEq.trans (L.castRight_heq _ _) (HEq.trans (L.castRight_heq _ _) ?_)
            refine L.comp_heq rfl hS1 hS2 _ _ _ _ (L.castRight_heq _ _).symm ?_
            refine HEq.trans (L.castRight_heq _ _) ?_
            have hj' := hjEq
            rw [(snocNs_snoc hNs₁').1] at hj'
            rw [L.c_idx_congr hj']
            exact L.c_heq hS1 (by omega) (by omega)
          rw [hd_eq]
          exact QuotMod.sound (BinRel.rel_b (A := mFoldFusion (F :: rest)) (B := B)
            (mFoldAdm_parity hNs₁) hNb₁ hNb₂ jb hjb1 hjb _ _ v0)
        exact hsub _ _ hNb1 hNb2 _ _ hNsEq _ _ _ _ (snocNs (F :: rest) B hNs₁').hEq
          (snocNs (F :: rest) B (hc.adm hNs₁')).hEq _ _ hvA _ _ hv0 hvAct
    | @rel_b _ _ Ns₁' Ns₂' hNs₁' v₁' v₂' j hc d1 =>
      dsimp only [QuotMod.evalExpr, psiGen]
      rcases mVecCdag_snoc_cases (F :: rest) B hNs₁' hc with
        ⟨hNb, hcA, hvB⟩ | ⟨nb, hNsEq, hNb1, hNb2, jb, hjb1, hjb, v0, hjEq, hvA, hv0, hvAct⟩
      · have hsub : ∀ (Nb₁ Nb₂ : Nat) (hNbEq : Nb₁ = Nb₂)
            (Ns₁ Ns₂ : List Nat) (hNs₁ : mFoldAdm (F :: rest) Ns₁) (hNs₂ : mFoldAdm (F :: rest) Ns₂)
            (hNb₁ : B.adm Nb₁) (hNb₂ : B.adm Nb₂)
            (hEq₁ : Ns₁' = Ns₁ ++ [Nb₁]) (hEq₂ : Ns₂' = Ns₂ ++ [Nb₂])
            (vec₁ : MFamVec (F :: rest) Ns₁) (vec₂ : MFamVec (F :: rest) Ns₂)
            (hcA' : MVecCdag 0 j vec₁ vec₂)
            (vb₁ : B.Obj Nb₁) (vb₂ : B.Obj Nb₂) (hvb : HEq vb₁ vb₂),
            psiSnoc (F :: rest) B hNs₁ hNb₁
              (L.castRight (by rw [hEq₁]) (L.comp d1 (L.castLeft hc.sum.symm
                (L.cdag (L.sumAcc 0 Ns₁') j (by have := hc.bound; omega))))) vec₁ vb₁ =
            psiSnoc (F :: rest) B hNs₂ hNb₂ (L.castRight (by rw [hEq₂]) d1) vec₂ vb₂ := by
          intro Nb₁ Nb₂ hNbEq Ns₁ Ns₂ hNs₁ hNs₂ hNb₁ hNb₂ hEq₁ hEq₂ vec₁ vec₂ hcA' vb₁ vb₂ hvb
          subst hNbEq; subst hEq₁; subst hEq₂
          rw [eq_of_heq hvb]
          dsimp only [psiSnoc]
          have hna : L.sumAcc 0 Ns₂ = L.sumAcc 0 Ns₁ + 2 := hcA'.sum
          have hbnd := hcA'.bound
          have hS1 : L.sumAcc 0 (Ns₁ ++ [Nb₁]) = L.sumAcc 0 Ns₁ + Nb₁ := L.sumAcc_append 0 Ns₁ [Nb₁]
          have hS2 : L.sumAcc 0 (Ns₂ ++ [Nb₁]) = L.sumAcc 0 Ns₂ + Nb₁ := L.sumAcc_append 0 Ns₂ [Nb₁]
          have hd1_eq : L.castRight (L.sumAcc_append 0 Ns₁ [Nb₁])
              (L.castRight rfl (L.comp d1 (L.castLeft hc.sum.symm
                (L.cdag (L.sumAcc 0 (Ns₁ ++ [Nb₁])) j (by have := hc.bound; omega))))) =
              L.comp (L.castRight (L.sumAcc_append 0 Ns₂ [Nb₁]) d1)
                (L.castLeft (by omega : L.sumAcc 0 Ns₁ + Nb₁ + 2 = L.sumAcc 0 Ns₂ + Nb₁)
                  (L.cdag (L.sumAcc 0 Ns₁ + Nb₁) j (by omega))) := by
            apply eq_of_heq
            refine HEq.trans (L.castRight_heq _ _) (HEq.trans (L.castRight_heq _ _) ?_)
            refine L.comp_heq rfl (by omega) hS1 _ _ _ _ (L.castRight_heq _ _).symm ?_
            refine HEq.trans (L.castLeft_heq _ _) (HEq.trans ?_ (L.castLeft_heq _ _).symm)
            exact L.cdag_heq hS1 _ _
          rw [hd1_eq]
          have hna2 : (mFoldFusion (F :: rest)).adm (L.sumAcc 0 Ns₁ + 2) := hna ▸ mFoldAdm_parity hNs₂
          have hc_bin := bin_rel_c (mFoldFusion (F :: rest)) B (mFoldAdm_parity hNs₁) hna2 hNb₁ j hbnd.1 hbnd.2
            (L.castRight (by rw [hS2]; omega :
              L.sumAcc 0 (Ns₂ ++ [Nb₁]) = L.sumAcc 0 Ns₁ + 2 + Nb₁) d1)
            (mFoldOf (F :: rest) ⟨Ns₁, hNs₁, L.id (L.sumAcc 0 Ns₁), vec₁⟩) vb₂
          have hcd_eq : L.comp (L.castRight (by rw [hS2]; omega :
                L.sumAcc 0 (Ns₂ ++ [Nb₁]) = L.sumAcc 0 Ns₁ + 2 + Nb₁) d1)
              (L.castLeft (by omega : L.sumAcc 0 Ns₁ + Nb₁ + 2 = L.sumAcc 0 Ns₁ + 2 + Nb₁)
                (L.cdag (L.sumAcc 0 Ns₁ + Nb₁) j (by omega))) =
              L.comp (L.castRight (L.sumAcc_append 0 Ns₂ [Nb₁]) d1)
                (L.castLeft (by omega : L.sumAcc 0 Ns₁ + Nb₁ + 2 = L.sumAcc 0 Ns₂ + Nb₁)
                  (L.cdag (L.sumAcc 0 Ns₁ + Nb₁) j (by omega))) := by
            apply eq_of_heq
            refine L.comp_heq rfl (by dsimp only [L.sumAcc] at *; omega) rfl _ _ _ _
              ((L.castRight_heq _ _).trans (L.castRight_heq _ _).symm) ?_
            exact (L.castLeft_heq _ _).trans (L.castLeft_heq _ _).symm
          rw [← hcd_eq, hc_bin]
          have hsubB : ∀ (A1 A2 : Nat) (hA : A1 = A2) (hA1 : (mFoldFusion (F :: rest)).adm A1)
              (hA2 : (mFoldFusion (F :: rest)).adm A2)
              (dx : L cr β N (A1 + Nb₁)) (dy : L cr β N (A2 + Nb₁)) (hdx : HEq dx dy)
              (ux : (mFoldFusion (F :: rest)).Obj A1) (uy : (mFoldFusion (F :: rest)).Obj A2) (hux : HEq ux uy),
              binOf (mFoldFusion (F :: rest)) B ⟨A1, Nb₁, hA1, hNb₁, dx, ux, vb₂⟩ =
              binOf (mFoldFusion (F :: rest)) B ⟨A2, Nb₁, hA2, hNb₁, dy, uy, vb₂⟩ := by
            intro A1 A2 hA hA1 hA2 dx dy hdx ux uy hux
            subst hA; rw [eq_of_heq hdx, eq_of_heq hux]
          refine hsubB (L.sumAcc 0 Ns₁ + 2) (L.sumAcc 0 Ns₂) hna.symm _ _ _ _
            ((L.castRight_heq _ _).trans (L.castRight_heq _ _).symm) _ _ ?_
          change HEq ((mFoldFusion (F :: rest)).act (L.cdag (L.sumAcc 0 Ns₁) j _)
            (mFoldOf (F :: rest) ⟨Ns₁, hNs₁, L.id (L.sumAcc 0 Ns₁), vec₁⟩))
            (mFoldOf (F :: rest) ⟨Ns₂, hNs₂, L.id (L.sumAcc 0 Ns₂), vec₂⟩)
          have hrelM : mFoldOf (F :: rest) ⟨Ns₁, hNs₁,
              L.comp (L.id (L.sumAcc 0 Ns₂)) (L.castLeft hcA'.sum.symm (L.cdag (L.sumAcc 0 Ns₁) j (by omega))), vec₁⟩ =
              mFoldOf (F :: rest) ⟨Ns₂, hcA'.adm hNs₁, L.id (L.sumAcc 0 Ns₂), vec₂⟩ :=
            QuotMod.sound (MRel.rel_b hNs₁ j hcA' (L.id (L.sumAcc 0 Ns₂)))
          have hsub_m : ∀ (A1 A2 : Nat) (hA : A1 = A2)
              (d₁ : L cr β A1 (L.sumAcc 0 Ns₁)) (d₂ : L cr β A2 (L.sumAcc 0 Ns₁)),
              HEq d₁ d₂ →
              HEq (mFoldOf (F :: rest) ⟨Ns₁, hNs₁, d₁, vec₁⟩)
                (mFoldOf (F :: rest) ⟨Ns₁, hNs₁, d₂, vec₁⟩) := by
            intro A1 A2 hA d₁ d₂ hd; subst hA; rw [eq_of_heq hd]
          refine HEq.trans (hsub_m _ _ hna.symm _ _ ?_) (heq_of_eq hrelM)
          dsimp only
          rw [L.comp_id, L.id_comp]
          exact (L.castLeft_heq _ _).symm
        exact hsub _ _ hNb _ _ _ _ _ _ (snocNs (F :: rest) B hNs₁').hEq
          (snocNs (F :: rest) B (hc.adm hNs₁')).hEq _ _ hcA _ _ hvB
      · have hsub : ∀ (Nb₁ Nb₂ : Nat) (hNb1' : Nb₁ = nb) (hNb2' : Nb₂ = nb + 2)
            (Ns₁ Ns₂ : List Nat) (hNsEq' : Ns₁ = Ns₂)
            (hNs₁ : mFoldAdm (F :: rest) Ns₁) (hNs₂ : mFoldAdm (F :: rest) Ns₂)
            (hNb₁ : B.adm Nb₁) (hNb₂ : B.adm Nb₂)
            (hEq₁ : Ns₁' = Ns₁ ++ [Nb₁]) (hEq₂ : Ns₂' = Ns₂ ++ [Nb₂])
            (vec₁ : MFamVec (F :: rest) Ns₁) (vec₂ : MFamVec (F :: rest) Ns₂) (hvec : HEq vec₁ vec₂)
            (vb₁ : B.Obj Nb₁) (vb₂ : B.Obj Nb₂) (hvb1 : HEq v0 vb₁) (hvb2 : HEq (B.act (L.cdag nb jb (by omega)) v0) vb₂),
            psiSnoc (F :: rest) B hNs₁ hNb₁
              (L.castRight (by rw [hEq₁]) (L.comp d1 (L.castLeft hc.sum.symm
                (L.cdag (L.sumAcc 0 Ns₁') j (by have := hc.bound; omega))))) vec₁ vb₁ =
            psiSnoc (F :: rest) B hNs₂ hNb₂ (L.castRight (by rw [hEq₂]) d1) vec₂ vb₂ := by
          intro Nb₁ Nb₂ hNb1' hNb2' Ns₁ Ns₂ hNsEq' hNs₁ hNs₂ hNb₁ hNb₂ hEq₁ hEq₂ vec₁ vec₂ hvec vb₁ vb₂ hvb1 hvb2
          subst Nb₁; subst Nb₂; subst hNsEq'; subst hEq₁; subst hEq₂
          rw [eq_of_heq hvec, ← eq_of_heq hvb1, ← eq_of_heq hvb2]
          dsimp only [psiSnoc]
          have hd_eq : L.castRight (L.sumAcc_append 0 Ns₁ [nb])
              (L.castRight rfl (L.comp d1 (L.castLeft hc.sum.symm
                (L.cdag (L.sumAcc 0 (Ns₁ ++ [nb])) j (by have := hc.bound; omega))))) =
              L.comp (L.castRight (L.sumAcc_append 0 Ns₁ [nb + 2]) d1)
                (L.castLeft (by omega : L.sumAcc 0 Ns₁ + nb + 2 = L.sumAcc 0 Ns₁ + (nb + 2))
                  (L.cdag (L.sumAcc 0 Ns₁ + nb) (jb + L.sumAcc 0 Ns₁) (by omega))) := by
            have hS1 : L.sumAcc 0 (Ns₁ ++ [nb]) = L.sumAcc 0 Ns₁ + nb := L.sumAcc_append 0 Ns₁ [nb]
            have hS2 : L.sumAcc 0 (Ns₁ ++ [nb + 2]) = L.sumAcc 0 Ns₁ + (nb + 2) := L.sumAcc_append 0 Ns₁ [nb + 2]
            apply eq_of_heq
            refine HEq.trans (L.castRight_heq _ _) (HEq.trans (L.castRight_heq _ _) ?_)
            refine L.comp_heq rfl hS2 hS1 _ _ _ _ (L.castRight_heq _ _).symm ?_
            refine HEq.trans (L.castLeft_heq _ _) (HEq.trans ?_ (L.castLeft_heq _ _).symm)
            have hj' := hjEq
            rw [(snocNs_snoc hNs₁').1] at hj'
            rw [L.cdag_idx_congr hj']
            exact L.cdag_heq hS1 (by omega) (by omega)
          rw [hd_eq]
          exact QuotMod.sound (BinRel.rel_d (A := mFoldFusion (F :: rest)) (B := B)
            (mFoldAdm_parity hNs₁) hNb₁ hNb₂ jb hjb1 hjb _ _ v0)
        exact hsub _ _ hNb1 hNb2 _ _ hNsEq _ _ _ _ (snocNs (F :: rest) B hNs₁').hEq
          (snocNs (F :: rest) B (hc.adm hNs₁')).hEq _ _ hvA _ _ hv0 hvAct
    | @rel_c _ _ _ na rNs' hNs hNs' d1 u₁ rVec' =>
      dsimp only [QuotMod.evalExpr]
      let sr := snocNs rest B hNs.2
      let pr := snocVecSplit rest B hNs.2 rVec'
      have hsub : ∀ (rNs : List Nat) (Nb : Nat) (hEq : rNs' = rNs ++ [Nb])
          (hrNs : mFoldAdm rest rNs) (hNb : B.adm Nb) (hrVec : MFamVec rest rNs) (vB : B.Obj Nb)
          (hVecEq : HEq (hrVec.snoc vB) rVec')
          (d1' : L cr β N (L.sumAcc 0 ((na + 1) :: (rNs ++ [Nb])))),
          HEq d1' d1 →
          psiGen (F :: rest) B ⟨(na + 1) :: (rNs ++ [Nb]),
            mFoldAdm_snoc (fs := F :: rest) (Ns := (na + 1) :: rNs)
              (⟨hNs.1, hrNs⟩ : mFoldAdm (F :: rest) ((na + 1) :: rNs)) hNb,
            L.comp d1' (L.om (L.sumAcc 0 ((na + 1) :: (rNs ++ [Nb])))),
            MFamVec.snoc (fs := F :: rest) (Ns := (na + 1) :: rNs) (u₁, hrVec) vB⟩ =
          psiGen (F :: rest) B ⟨(na + 1) :: (rNs.map (· + 2) ++ [Nb + 2]),
            mFoldAdm_snoc (fs := F :: rest) (Ns := (na + 1) :: rNs.map (· + 2))
              (⟨hNs.1, mFoldAdm_map_add2 hrNs⟩ : mFoldAdm (F :: rest) ((na + 1) :: rNs.map (· + 2)))
              (B.adm_add2 hNb),
            L.comp d1' (L.castLeft (by simp [L.sumAcc] :
                L.sumAcc (na + 1) (rNs ++ [Nb]) = L.sumAcc 0 ((na + 1) :: (rNs ++ [Nb])))
              (L.castRight (by
                  rw [show L.sumAcc 0 ((na + 1) :: (rNs.map (· + 2) ++ [Nb + 2])) =
                    L.sumAcc (na + 1) ((rNs ++ [Nb]).map (· + 2)) by rw [List.map_append]; simp [L.sumAcc]]
                  rw [sumAcc_map_add2] :
                    L.sumAcc (na + 1) (rNs ++ [Nb]) + L.twoMul (rNs ++ [Nb]).length =
                    L.sumAcc 0 ((na + 1) :: (rNs.map (· + 2) ++ [Nb + 2])))
                (L.cChainAt (na + 1) (na + 1) (rNs ++ [Nb])
                  (L.cChainOk_le (na + 1) (na + 1) (by omega) (rNs ++ [Nb]))))),
            MFamVec.snoc (fs := F :: rest) (Ns := (na + 1) :: rNs.map (· + 2))
              (F.act (L.om (na + 1)) u₁, hrVec.mapCdags0) (B.act (L.cdag Nb 0 (by omega)) vB)⟩ := by
        intro rNs Nb hEq hrNs hNb hrVec vB hVecEq d1' hd1'
        have hAdmA : mFoldAdm (F :: rest) ((na + 1) :: rNs) := ⟨hNs.1, hrNs⟩
        have hAdmA' : mFoldAdm (F :: rest) ((na + 1) :: rNs.map (· + 2)) :=
          ⟨hNs.1, mFoldAdm_map_add2 hrNs⟩
        have hNb2 : B.adm (Nb + 2) := B.adm_add2 hNb
        change psiGen (F :: rest) B ⟨((na + 1) :: rNs) ++ [Nb],
            mFoldAdm_snoc hAdmA hNb,
            L.comp d1' (L.om (L.sumAcc 0 ((na + 1) :: (rNs ++ [Nb])))),
            MFamVec.snoc (u₁, hrVec) vB⟩ =
          psiGen (F :: rest) B ⟨((na + 1) :: rNs.map (· + 2)) ++ [Nb + 2],
            mFoldAdm_snoc hAdmA' hNb2,
            L.comp d1' (L.castLeft (by simp [L.sumAcc] :
                L.sumAcc (na + 1) (rNs ++ [Nb]) = L.sumAcc 0 ((na + 1) :: (rNs ++ [Nb])))
              (L.castRight (by
                  rw [show L.sumAcc 0 ((na + 1) :: (rNs.map (· + 2) ++ [Nb + 2])) =
                    L.sumAcc (na + 1) ((rNs ++ [Nb]).map (· + 2)) by rw [List.map_append]; simp [L.sumAcc]]
                  rw [sumAcc_map_add2] :
                    L.sumAcc (na + 1) (rNs ++ [Nb]) + L.twoMul (rNs ++ [Nb]).length =
                    L.sumAcc 0 ((na + 1) :: (rNs.map (· + 2) ++ [Nb + 2])))
                (L.cChainAt (na + 1) (na + 1) (rNs ++ [Nb])
                  (L.cChainOk_le (na + 1) (na + 1) (by omega) (rNs ++ [Nb]))))),
            MFamVec.snoc (F.act (L.om (na + 1)) u₁, hrVec.mapCdags0) (B.act (L.cdag Nb 0 (by omega)) vB)⟩
        rw [psiGen_snoc (F :: rest) B hAdmA hNb _ (u₁, hrVec) vB]
        rw [psiGen_snoc (F :: rest) B hAdmA' hNb2 _ (F.act (L.om (na + 1)) u₁, hrVec.mapCdags0) (B.act (L.cdag Nb 0 (by omega)) vB)]
        dsimp only [psiSnoc]
        have hNa_pos : 0 < L.sumAcc 0 ((na + 1) :: rNs) := by
          change 0 < L.sumAcc (0 + (na + 1)) rNs
          have := L.le_sumAcc (0 + (na + 1)) rNs; omega
        have he_lhs : binOf (mFoldFusion (F :: rest)) B
              ⟨L.sumAcc 0 ((na + 1) :: rNs), Nb, mFoldAdm_parity hAdmA, hNb,
                L.castRight (L.sumAcc_append 0 ((na + 1) :: rNs) [Nb])
                  (L.comp d1' (L.om (L.sumAcc 0 ((na + 1) :: (rNs ++ [Nb]))))),
                mFoldOf (F :: rest) ⟨(na + 1) :: rNs, hAdmA, L.id (L.sumAcc 0 ((na + 1) :: rNs)), (u₁, hrVec)⟩, vB⟩ =
            binOf (mFoldFusion (F :: rest)) B
              ⟨L.sumAcc 0 ((na + 1) :: rNs), Nb + 2, mFoldAdm_parity hAdmA, hNb2,
                L.comp (L.castRight (L.sumAcc_append 0 ((na + 1) :: rNs) [Nb]) d1')
                  (L.c (L.sumAcc 0 ((na + 1) :: rNs) + Nb) (L.sumAcc 0 ((na + 1) :: rNs)) (by omega)),
                (mFoldFusion (F :: rest)).act (L.om (L.sumAcc 0 ((na + 1) :: rNs)))
                  (mFoldOf (F :: rest) ⟨(na + 1) :: rNs, hAdmA, L.id (L.sumAcc 0 ((na + 1) :: rNs)), (u₁, hrVec)⟩),
                B.act (L.cdag Nb 0 (by omega)) vB⟩ := by
          have hrel_e := bin_rel_e_pos (mFoldFusion (F :: rest)) B hNa_pos (mFoldAdm_parity hAdmA) hNb hNb2
            (L.castRight (L.sumAcc_append 0 ((na + 1) :: rNs) [Nb]) d1')
            (mFoldOf (F :: rest) ⟨(na + 1) :: rNs, hAdmA, L.id (L.sumAcc 0 ((na + 1) :: rNs)), (u₁, hrVec)⟩) vB
          rw [← hrel_e]
          congr 1; congr 1; apply eq_of_heq
          refine HEq.trans (L.castRight_heq _ _) ?_
          refine L.comp_heq rfl (L.sumAcc_append 0 ((na + 1) :: rNs) [Nb])
            (L.sumAcc_append 0 ((na + 1) :: rNs) [Nb]) _ _ _ _ (L.castRight_heq _ _).symm ?_
          have h_om : ∀ (a b : Nat), a = b → HEq (L.om (cr := cr) (β := β) a) (L.om b) := fun a b h => by
            subst h; exact HEq.rfl
          exact h_om _ _ (L.sumAcc_append 0 ((na + 1) :: rNs) [Nb])
        rw [he_lhs]
        have hM_om : (mFoldFusion (F :: rest)).act (L.om (L.sumAcc 0 ((na + 1) :: rNs)))
              (mFoldOf (F :: rest) ⟨(na + 1) :: rNs, hAdmA, L.id (L.sumAcc 0 ((na + 1) :: rNs)), (u₁, hrVec)⟩) =
            (mFoldFusion (F :: rest)).act
              (L.castLeft (by simp [L.sumAcc] : L.sumAcc (na + 1) rNs = L.sumAcc 0 ((na + 1) :: rNs))
                (L.castRight (by
                    rw [show L.sumAcc 0 ((na + 1) :: rNs.map (· + 2)) = L.sumAcc (na + 1) (rNs.map (· + 2)) by simp [L.sumAcc]]
                    rw [sumAcc_map_add2] : L.sumAcc (na + 1) rNs + L.twoMul rNs.length =
                      L.sumAcc 0 ((na + 1) :: rNs.map (· + 2)))
                  (L.cChainAt (na + 1) (na + 1) rNs (L.cChainOk_le (na + 1) (na + 1) (by omega) rNs))))
              (mFoldOf (F :: rest) ⟨(na + 1) :: rNs.map (· + 2), hAdmA',
                L.id (L.sumAcc 0 ((na + 1) :: rNs.map (· + 2))),
                (F.act (L.om (na + 1)) u₁, hrVec.mapCdags0)⟩) := by
          change mFoldOf (F :: rest) ⟨(na + 1) :: rNs, hAdmA, L.comp (L.om _) (L.id _), (u₁, hrVec)⟩ =
            mFoldOf (F :: rest) ⟨(na + 1) :: rNs.map (· + 2), hAdmA', L.comp _ (L.id _), _⟩
          rw [L.comp_id]
          have hrc := QuotMod.sound (cr := cr)
            (MRel.rel_c hAdmA hAdmA' (L.id (L.sumAcc 0 ((na + 1) :: rNs))) u₁ hrVec)
          rw [L.id_comp] at hrc
          change QuotMod.mk (ModExpr.of _) = QuotMod.mk (ModExpr.of _)
          rw [hrc, L.id_comp, L.comp_id]
        rw [hM_om]
        have hS1 : L.sumAcc 0 ((na + 1) :: rNs) = L.sumAcc (na + 1) rNs := by simp [L.sumAcc]
        have hS2 : L.sumAcc 0 ((na + 1) :: rNs.map (· + 2)) = L.sumAcc (na + 1) rNs + L.twoMul rNs.length := by
          rw [show L.sumAcc 0 ((na + 1) :: rNs.map (· + 2)) = L.sumAcc (na + 1) (rNs.map (· + 2)) by simp [L.sumAcc]]
          exact sumAcc_map_add2 (na + 1) rNs
        have hsubA : ∀ (A1 A2 : Nat) (hA1 : A1 = L.sumAcc (na + 1) rNs)
            (hA2 : A2 = L.sumAcc (na + 1) rNs + L.twoMul rNs.length)
            (hAdm1 : (mFoldFusion (F :: rest)).adm A1) (hAdm2 : (mFoldFusion (F :: rest)).adm A2)
            (d_in : L cr β N (A1 + (Nb + 2)))
            (d_cc : L cr β A1 A2) (u_in : (mFoldFusion (F :: rest)).Obj A2),
            HEq d_in (L.comp (L.castRight (L.sumAcc_append 0 ((na + 1) :: rNs) [Nb]) d1')
              (L.c (L.sumAcc 0 ((na + 1) :: rNs) + Nb) (L.sumAcc 0 ((na + 1) :: rNs)) (by omega))) →
            HEq d_cc (L.cChainAt (cr := cr) (β := β) (na + 1) (na + 1) rNs
              (L.cChainOk_le (na + 1) (na + 1) (by omega) rNs)) →
            binOf (mFoldFusion (F :: rest)) B ⟨A1, Nb + 2, hAdm1, hNb2, d_in,
              (mFoldFusion (F :: rest)).act d_cc u_in, B.act (L.cdag Nb 0 (by omega)) vB⟩ =
            binOf (mFoldFusion (F :: rest)) B ⟨A2, Nb + 2, hAdm2, hNb2,
              L.castRight (by rw [hA2, ← hS2]; exact L.sumAcc_append 0 ((na + 1) :: rNs.map (· + 2)) [Nb + 2] :
                  L.sumAcc 0 ((na + 1) :: (rNs.map (· + 2) ++ [Nb + 2])) = A2 + (Nb + 2))
                (L.comp d1' (L.castLeft (by simp [L.sumAcc]) (L.castRight (by
                    rw [show L.sumAcc 0 ((na + 1) :: (rNs.map (· + 2) ++ [Nb + 2])) =
                      L.sumAcc (na + 1) ((rNs ++ [Nb]).map (· + 2)) by rw [List.map_append]; simp [L.sumAcc]]
                    rw [sumAcc_map_add2])
                  (L.cChainAt (na + 1) (na + 1) (rNs ++ [Nb])
                    (L.cChainOk_le (na + 1) (na + 1) (by omega) (rNs ++ [Nb])))))),
              u_in, B.act (L.cdag Nb 0 (by omega)) vB⟩ := by
          intro A1 A2 hA1 hA2 hAdm1 hAdm2 d_in d_cc u_in hd_in hd_cc
          subst hA1; subst hA2
          rw [eq_of_heq hd_cc]
          have hSA_add : L.sumAcc ((na + 1) + Nb + 2) rNs = L.sumAcc (na + 1) rNs + (Nb + 2) := by
            rw [Nat.add_assoc (na + 1) Nb 2, L.sumAcc_add]
          have hSA_0 : L.sumAcc (na + 1) rNs = L.sumAcc 0 rNs + (na + 1) := by
            rw [← Nat.zero_add (na + 1), L.sumAcc_add, Nat.zero_add]
          have hSA_app : L.sumAcc 0 ((na + 1) :: (rNs ++ [Nb])) = L.sumAcc (na + 1) rNs + Nb := by
            simp only [L.sumAcc, Nat.zero_add]; rw [L.sumAcc_append]
          have hd_in_eq : d_in = L.castRight (by rw [hSA_add])
              (L.comp (L.castRight hSA_app d1')
                (L.castRight hSA_add.symm
                  (L.c (L.sumAcc (na + 1) rNs + Nb) (na + 1 + L.sumAcc 0 rNs) (by omega)))) := by
            apply eq_of_heq
            refine HEq.trans hd_in (HEq.trans ?_ (L.castRight_heq _ _).symm)
            refine L.comp_heq rfl (by rw [hS1]) (by rw [hS1, hSA_add]; omega) _ _ _ _
              ((L.castRight_heq _ _).trans (L.castRight_heq _ _).symm) ?_
            refine HEq.trans ?_ (L.castRight_heq _ _).symm
            rw [L.c_idx_congr (by rw [hS1, hSA_0]; omega : L.sumAcc 0 ((na + 1) :: rNs) = na + 1 + L.sumAcc 0 rNs)]
            exact L.c_heq (by rw [hS1]) (by omega) (by rw [hSA_0]; omega)
          rw [hd_in_eq]
          have hpull := bin_pull_cChainAt_snoc (mFoldFusion (F :: rest)) B (na + 1) ((na + 1) + Nb + 2) (na + 1)
            rfl (by omega) rNs (L.cChainOk_le (na + 1) (na + 1) (by omega) rNs)
            (L.cChainOk_le ((na + 1) + Nb + 2) (na + 1) (by omega) rNs) hNb2 hAdm1 hAdm2
            (L.comp (L.castRight hSA_app d1')
              (L.castRight hSA_add.symm
                (L.c (L.sumAcc (na + 1) rNs + Nb) (na + 1 + L.sumAcc 0 rNs) (by omega))))
            u_in
            (B.act (L.cdag Nb 0 (by omega)) vB)
            hSA_add
          rw [hpull]
          congr 1; congr 1
          have hcs := L.cChainAt_snoc (cr := cr) (β := β) (na + 1) ((na + 1) + Nb + 2) (na + 1) rNs Nb
            rfl (L.cChainOk_le (na + 1) (na + 1) (by omega) (rNs ++ [Nb]))
            (L.cChainOk_le ((na + 1) + Nb + 2) (na + 1) (by omega) rNs)
            (by have := L.le_sumAcc (na + 1) rNs; omega)
            (by rw [hSA_add, L.sumAcc_append]; dsimp [L.sumAcc]; omega)
          have hcs_heq : HEq (L.cChainAt (cr := cr) (β := β) (na + 1) (na + 1) (rNs ++ [Nb])
              (L.cChainOk_le (na + 1) (na + 1) (by omega) (rNs ++ [Nb])))
              (L.comp (L.c (cr := cr) (β := β) (L.sumAcc (na + 1) rNs + Nb) (na + 1 + L.sumAcc 0 rNs) (by omega))
                (L.castLeft (by rw [hSA_add]; omega :
                    L.sumAcc ((na + 1) + Nb + 2) rNs = L.sumAcc (na + 1) rNs + Nb + 2)
                  (L.cChainAt (cr := cr) (β := β) ((na + 1) + Nb + 2) (na + 1) rNs
                    (L.cChainOk_le ((na + 1) + Nb + 2) (na + 1) (by omega) rNs)))) := by
            rw [hcs]
            exact HEq.trans (L.castLeft_heq _ _) (L.castRight_heq _ _)
          apply eq_of_heq
          refine HEq.trans ?_ (L.castRight_heq _ _).symm
          rw [L.comp_assoc]
          refine L.comp_heq rfl hSA_app.symm (by
              rw [show L.sumAcc 0 ((na + 1) :: (rNs.map (· + 2) ++ [Nb + 2])) =
                L.sumAcc (na + 1) ((rNs ++ [Nb]).map (· + 2)) by
                  rw [List.map_append]; dsimp [L.sumAcc]; rw [Nat.zero_add]; rfl]
              rw [sumAcc_map_add2, L.sumAcc_append, List.length_append, L.twoMul_eq, L.twoMul_eq]
              dsimp [L.sumAcc, List.length]; omega) _ _ _ _
            (L.castRight_heq _ _) ?_
          have hB_eq : L.sumAcc ((na + 1) + Nb + 2) rNs = L.sumAcc (na + 1) rNs + Nb + 2 := by
            rw [hSA_add, Nat.add_assoc]
          refine HEq.trans ?_
            (HEq.trans hcs_heq.symm ((L.castLeft_heq _ _).trans (L.castRight_heq _ _)).symm)
          have hC_eq : L.sumAcc (na + 1) rNs + L.twoMul rNs.length + (Nb + 2) =
              L.sumAcc ((na + 1) + Nb + 2) rNs + L.twoMul rNs.length := by
            rw [hSA_add]; omega
          refine L.comp_heq rfl hB_eq hC_eq _ _ _ _
            (L.castRight_heq _ _)
            ((L.castRight_heq _ _).trans (L.castLeft_heq _ _).symm)
        exact hsubA (L.sumAcc 0 ((na + 1) :: rNs)) (L.sumAcc 0 ((na + 1) :: rNs.map (· + 2)))
          hS1 hS2 (mFoldAdm_parity hAdmA) (mFoldAdm_parity hAdmA')
          _ _ _ HEq.rfl (HEq.trans (L.castLeft_heq _ _) (L.castRight_heq _ _))
      have hsrEq : rNs' = sr.Ns ++ [sr.Nb] := sr.hEq
      have hprEq : HEq (pr.1.snoc pr.2) rVec' := snocVecSplit_snoc_heq rest B hNs.2 rVec'
      have hSubDiag := hsub sr.Ns sr.Nb hsrEq sr.hNs sr.hNb pr.1 pr.2 hprEq
      let d1_sr : L cr β N (L.sumAcc 0 ((na + 1) :: (sr.Ns ++ [sr.Nb]))) :=
        L.castRight (congrArg (fun x => L.sumAcc 0 ((na + 1) :: x)) hsrEq) d1
      have hL_cong : psiGen (F :: rest) B ⟨(na + 1) :: rNs', hNs, L.comp d1 (L.om (L.sumAcc 0 ((na + 1) :: rNs'))), (u₁, rVec')⟩ =
          psiGen (F :: rest) B ⟨(na + 1) :: (sr.Ns ++ [sr.Nb]),
            mFoldAdm_snoc (fs := F :: rest) (Ns := (na + 1) :: sr.Ns) (⟨hNs.1, sr.hNs⟩ : mFoldAdm (F :: rest) ((na + 1) :: sr.Ns)) sr.hNb,
            L.comp d1_sr (L.om (L.sumAcc 0 ((na + 1) :: (sr.Ns ++ [sr.Nb])))),
            MFamVec.snoc (fs := F :: rest) (Ns := (na + 1) :: sr.Ns) (u₁, pr.1) pr.2⟩ := by
        have hsub0 : ∀ (L1 L2 : List Nat) (hL : L1 = L2)
            (hA1 : mFoldAdm ((F :: rest) ++ [B]) ((na + 1) :: L1))
            (hA2 : mFoldAdm ((F :: rest) ++ [B]) ((na + 1) :: L2))
            (dx1 : L cr β N (L.sumAcc 0 ((na + 1) :: L1)))
            (dx2 : L cr β N (L.sumAcc 0 ((na + 1) :: L2))) (hdx : HEq dx1 dx2)
            (vx1 : MFamVec ((F :: rest) ++ [B]) ((na + 1) :: L1))
            (vx2 : MFamVec ((F :: rest) ++ [B]) ((na + 1) :: L2)) (hvx : HEq vx1 vx2),
            psiGen (F :: rest) B ⟨(na + 1) :: L1, hA1, dx1, vx1⟩ =
            psiGen (F :: rest) B ⟨(na + 1) :: L2, hA2, dx2, vx2⟩ := by
          intro L1 L2 hL hA1 hA2 dx1 dx2 hdx vx1 vx2 hvx
          subst hL; rw [eq_of_heq hdx, eq_of_heq hvx]
        refine hsub0 rNs' (sr.Ns ++ [sr.Nb]) hsrEq _ _ _ _ ?_ _ _ ?_
        · refine L.comp_heq rfl (congrArg (fun x => L.sumAcc 0 ((na + 1) :: x)) hsrEq)
            (congrArg (fun x => L.sumAcc 0 ((na + 1) :: x)) hsrEq) _ _ _ _ (L.castRight_heq _ _).symm ?_
          have h_om : ∀ (a b : Nat), a = b → HEq (L.om (cr := cr) (β := β) a) (L.om b) := fun a b h => by
            subst h; exact HEq.rfl
          exact h_om _ _ (congrArg (fun x => L.sumAcc 0 ((na + 1) :: x)) hsrEq)
        · have hvpair : ∀ (L1 L2 : List Nat) (hL : L1 = L2)
              (x1 : MFamVec (rest ++ [B]) L1) (x2 : MFamVec (rest ++ [B]) L2),
              HEq x1 x2 → HEq (u₁, x1) (u₁, x2) := by
            intro L1 L2 hL x1 x2 hx; subst hL; rw [eq_of_heq hx]
          change HEq (u₁, rVec') (u₁, pr.1.snoc pr.2)
          exact hvpair _ _ hsrEq _ _ hprEq.symm
      have hmapEq : sr.Ns.map (· + 2) ++ [sr.Nb + 2] = rNs'.map (· + 2) :=
        (@List.map_append _ _ (· + 2) sr.Ns [sr.Nb]).symm.trans
          (congrArg (List.map (· + 2)) hsrEq.symm)
      have hR_cong : psiGen (F :: rest) B ⟨(na + 1) :: (sr.Ns.map (· + 2) ++ [sr.Nb + 2]),
            mFoldAdm_snoc (fs := F :: rest) (Ns := (na + 1) :: sr.Ns.map (· + 2))
              (⟨hNs.1, mFoldAdm_map_add2 sr.hNs⟩ : mFoldAdm (F :: rest) ((na + 1) :: sr.Ns.map (· + 2)))
              (B.adm_add2 sr.hNb),
            L.comp d1_sr (L.castLeft (by simp [L.sumAcc] :
                L.sumAcc (na + 1) (sr.Ns ++ [sr.Nb]) = L.sumAcc 0 ((na + 1) :: (sr.Ns ++ [sr.Nb])))
              (L.castRight (by
                  rw [show L.sumAcc 0 ((na + 1) :: (sr.Ns.map (· + 2) ++ [sr.Nb + 2])) =
                    L.sumAcc (na + 1) ((sr.Ns ++ [sr.Nb]).map (· + 2)) by rw [List.map_append]; simp [L.sumAcc]]
                  rw [sumAcc_map_add2] :
                    L.sumAcc (na + 1) (sr.Ns ++ [sr.Nb]) + L.twoMul (sr.Ns ++ [sr.Nb]).length =
                    L.sumAcc 0 ((na + 1) :: (sr.Ns.map (· + 2) ++ [sr.Nb + 2])))
                (L.cChainAt (na + 1) (na + 1) (sr.Ns ++ [sr.Nb])
                  (L.cChainOk_le (na + 1) (na + 1) (by omega) (sr.Ns ++ [sr.Nb]))))),
            MFamVec.snoc (fs := F :: rest) (Ns := (na + 1) :: sr.Ns.map (· + 2))
              (F.act (L.om (na + 1)) u₁, pr.1.mapCdags0) (B.act (L.cdag sr.Nb 0 (by omega)) pr.2)⟩ =
          psiGen (F :: rest) B ⟨(na + 1) :: rNs'.map (· + 2), hNs',
            L.comp d1 (L.castLeft (by simp [L.sumAcc]) (L.castRight (by
                rw [show L.sumAcc 0 ((na + 1) :: rNs'.map (· + 2)) = L.sumAcc (na + 1) (rNs'.map (· + 2)) by simp [L.sumAcc]]
                rw [sumAcc_map_add2]) (L.cChainAt (na + 1) (na + 1) rNs' (L.cChainOk_le (na + 1) (na + 1) (by omega) rNs')))),
            (F.act (L.om (na + 1)) u₁, rVec'.mapCdags0)⟩ := by
        have hsub0 : ∀ (L1 L2 : List Nat) (hL : L1 = L2)
            (hA1 : mFoldAdm ((F :: rest) ++ [B]) ((na + 1) :: L1))
            (hA2 : mFoldAdm ((F :: rest) ++ [B]) ((na + 1) :: L2))
            (dx1 : L cr β N (L.sumAcc 0 ((na + 1) :: L1)))
            (dx2 : L cr β N (L.sumAcc 0 ((na + 1) :: L2))) (hdx : HEq dx1 dx2)
            (vx1 : MFamVec ((F :: rest) ++ [B]) ((na + 1) :: L1))
            (vx2 : MFamVec ((F :: rest) ++ [B]) ((na + 1) :: L2)) (hvx : HEq vx1 vx2),
            psiGen (F :: rest) B ⟨(na + 1) :: L1, hA1, dx1, vx1⟩ =
            psiGen (F :: rest) B ⟨(na + 1) :: L2, hA2, dx2, vx2⟩ := by
          intro L1 L2 hL hA1 hA2 dx1 dx2 hdx vx1 vx2 hvx
          subst hL; rw [eq_of_heq hdx, eq_of_heq hvx]
        refine hsub0 _ _ hmapEq _ _ _ _ ?_ _ _ ?_
        · refine L.comp_heq rfl (congrArg (fun x => L.sumAcc 0 ((na + 1) :: x)) hsrEq).symm
            (congrArg (fun x => L.sumAcc 0 ((na + 1) :: x)) hmapEq) _ _ _ _ (L.castRight_heq _ _) ?_
          have hcc : ∀ (L1 L2 : List Nat) (hL : L1 = L2)
              (h1 : L.cChainOk (na + 1) (na + 1) L1) (h2 : L.cChainOk (na + 1) (na + 1) L2),
              HEq (L.cChainAt (cr := cr) (β := β) (na + 1) (na + 1) L1 h1)
                  (L.cChainAt (cr := cr) (β := β) (na + 1) (na + 1) L2 h2) := fun L1 L2 hL h1 h2 => by
            subst hL; exact HEq.rfl
          refine HEq.trans (L.castLeft_heq _ _) (HEq.trans (L.castRight_heq _ _) ?_)
          exact HEq.trans (hcc _ _ hsrEq.symm _ _)
            ((L.castLeft_heq _ _).trans (L.castRight_heq _ _)).symm
        · change HEq (F.act (L.om (na + 1)) u₁, pr.1.mapCdags0.snoc (B.act (L.cdag sr.Nb 0 (by omega)) pr.2))
            (F.act (L.om (na + 1)) u₁, rVec'.mapCdags0)
          have hmcd : HEq (pr.1.mapCdags0.snoc (B.act (L.cdag sr.Nb 0 (by omega)) pr.2)) rVec'.mapCdags0 := by
            have hcast_heq : ∀ (A1 A2 : List Nat) (hA : A1 = A2) (x : MFamVec (rest ++ [B]) A1),
                HEq (MFamVec.cast hA x) x := by
              intro A1 A2 hA x; subst hA; exact HEq.rfl
            have hm1 : HEq (pr.1.mapCdags0.snoc (B.act (L.cdag sr.Nb 0 (by omega)) pr.2))
                ((pr.1.snoc pr.2).mapCdags0) := by
              rw [MFamVec.mapCdags0_snoc pr.1 pr.2]
              exact (hcast_heq _ _ (@List.map_append _ _ (· + 2) sr.Ns [sr.Nb]).symm
                (pr.1.mapCdags0.snoc (B.act (L.cdag sr.Nb 0 (by omega)) pr.2))).symm
            have hmc : ∀ (A1 A2 : List Nat) (hA : A1 = A2) (x1 : MFamVec (rest ++ [B]) A1) (x2 : MFamVec (rest ++ [B]) A2),
                HEq x1 x2 → HEq x1.mapCdags0 x2.mapCdags0 := by
              intro A1 A2 hA x1 x2 hx; subst hA; rw [eq_of_heq hx]
            exact HEq.trans hm1 (hmc _ _ hsrEq.symm _ _ hprEq)
          have hvpair : ∀ (L1 L2 : List Nat) (hL : L1 = L2)
              (x1 : MFamVec (rest ++ [B]) L1) (x2 : MFamVec (rest ++ [B]) L2),
              HEq x1 x2 → HEq (F.act (L.om (na + 1)) u₁, x1) (F.act (L.om (na + 1)) u₁, x2) := by
            intro L1 L2 hL x1 x2 hx; subst hL; rw [eq_of_heq hx]
          exact hvpair _ _ hmapEq _ _ hmcd
      exact hL_cong.trans ((hSubDiag d1_sr (L.castRight_heq _ _)).trans hR_cong))

private def psiHom (F : Family cr β) (rest : List (Family cr β)) (B : Family cr β) :
    FamilyHom (mFoldFusion ((F :: rest) ++ [B])) (binFusion (mFoldFusion (F :: rest)) B) where
  parity_eq := mFoldParity_snoc (F :: rest) B
  map := fun _ => psiToFun F rest B _
  map_act := fun {N' N} _ _ d1 x =>
    QuotMod.ext_of ((binFusion (mFoldFusion (F :: rest)) B).rmod N')
      (φ := RLinMap.comp (psiToFun F rest B N') ((mFoldFusion ((F :: rest) ++ [B])).actLin d1))
      (ψ := RLinMap.comp ((binFusion (mFoldFusion (F :: rest)) B).actLin d1) (psiToFun F rest B N))
      (fun g => by
        dsimp only [RLinMap.comp, Family.actLin, QuotMod.lift, psiToFun, psiGen, psiSnoc]
        change binOf (mFoldFusion (F :: rest)) B ⟨_, _, _, _,
          L.castRight _ (L.castRight _ (L.comp d1 g.diag)), _, _⟩ =
          binOf (mFoldFusion (F :: rest)) B ⟨_, _, _, _,
            L.comp d1 (L.castRight _ (L.castRight _ g.diag)), _, _⟩
        rw [L.comp_castRight, L.comp_castRight]) x

def mFoldFusion_snoc (F : Family cr β) (rest : List (Family cr β)) (B : Family cr β) :
    FamilyIso (binFusion (mFoldFusion (F :: rest)) B) (mFoldFusion ((F :: rest) ++ [B])) where
  toHom := phiHom (F :: rest) B
  invHom := psiHom F rest B
  left_inv := fun {N} hN =>
    QuotMod.ext_of ((binFusion (mFoldFusion (F :: rest)) B).rmod N)
      (φ := RLinMap.comp (psiToFun F rest B N) (phiToFun (F :: rest) B N))
      (ψ := { toFun := fun x => x, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl })
      (fun g => by
        rcases g with ⟨Na, Nb, hNa, hNb, diag, u, v⟩
        change (psiToFun F rest B N).toFun ((snocPullM (F :: rest) B hNb diag v).toFun u) =
          binOf (mFoldFusion (F :: rest)) B ⟨Na, Nb, hNa, hNb, diag, u, v⟩
        refine QuotMod.ext_of ((binFusion (mFoldFusion (F :: rest)) B).rmod N)
          (φ := RLinMap.comp (psiToFun F rest B N) (snocPullM (F :: rest) B hNb diag v))
          (ψ := {
            toFun := fun u' => binOf (mFoldFusion (F :: rest)) B ⟨Na, Nb, hNa, hNb, diag, u', v⟩
            map_add := fun u₁ u₂ => QuotMod.sound (BinRel.lin_u_add hNa hNb diag u₁ u₂ v)
            map_smul := fun r u' => QuotMod.sound (BinRel.lin_u_smul hNa hNb r diag u' v) })
          (fun gA => by
            rcases gA with ⟨NsA, hNsA, dA, vecA⟩
            change (psiToFun F rest B N).toFun ((snocPullDiag (F :: rest) B hNb hNsA diag vecA v).toFun dA) =
              binOf (mFoldFusion (F :: rest)) B ⟨Na, Nb, hNa, hNb, diag, mFoldOf (F :: rest) ⟨NsA, hNsA, dA, vecA⟩, v⟩
            refine QuotMod.ext_of ((binFusion (mFoldFusion (F :: rest)) B).rmod N)
              (φ := RLinMap.comp (psiToFun F rest B N) (snocPullDiag (F :: rest) B hNb hNsA diag vecA v))
              (ψ := {
                toFun := fun d' => binOf (mFoldFusion (F :: rest)) B
                  ⟨Na, Nb, hNa, hNb, diag, mFoldOf (F :: rest) ⟨NsA, hNsA, d', vecA⟩, v⟩
                map_add := fun a b => by
                  have hadd : mFoldOf (F :: rest) ⟨NsA, hNsA, (L.rmod Na (L.sumAcc 0 NsA)).add a b, vecA⟩ =
                      QuotMod.rmod.add (mFoldOf (F :: rest) ⟨NsA, hNsA, a, vecA⟩)
                        (mFoldOf (F :: rest) ⟨NsA, hNsA, b, vecA⟩) :=
                    QuotMod.sound (MRel.lin_diag_add hNsA a b vecA)
                  rw [hadd]
                  exact QuotMod.sound (BinRel.lin_u_add hNa hNb diag _ _ v)
                map_smul := fun r a => by
                  have hsmul : mFoldOf (F :: rest) ⟨NsA, hNsA, (L.rmod Na (L.sumAcc 0 NsA)).smul r a, vecA⟩ =
                      QuotMod.rmod.smul r (mFoldOf (F :: rest) ⟨NsA, hNsA, a, vecA⟩) :=
                    QuotMod.sound (MRel.lin_diag_smul hNsA r a vecA)
                  rw [hsmul]
                  exact QuotMod.sound (BinRel.lin_u_smul hNa hNb r diag _ v) })
              (fun w => by
                change (psiToFun F rest B N).toFun (snocPullWord (F :: rest) B hNb hNsA diag vecA v w) = _
                dsimp only [snocPullWord]
                change psiGen (F :: rest) B ⟨NsA ++ [Nb + L.twoMul (rWord w)],
                  mFoldAdm_snoc hNsA (adm_add_twoMul B hNb (rWord w)),
                  L.comp diag (L.castRight (by
                    rw [L.sumAcc_append, show ∀ a b, L.sumAcc a [b] = a + b from fun _ _ => rfl]
                    have := L.twoMul_eq (rWord w); omega) (rhoWord w Nb)),
                  vecA.snoc (B.act (L.cdag0Pow Nb (rWord w)) v)⟩ = _
                rw [psiGen_snoc (F :: rest) B hNsA (adm_add_twoMul B hNb (rWord w)) _ vecA
                  (B.act (L.cdag0Pow Nb (rWord w)) v)]
                dsimp only [psiSnoc]
                have hbp := bin_pull_word (mFoldFusion (F :: rest)) B hNa (mFoldAdm_parity hNsA) hNb w
                  (adm_add_twoMul B hNb (rWord w)) diag
                  (mFoldOf (F :: rest) ⟨NsA, hNsA, L.id (L.sumAcc 0 NsA), vecA⟩) v
                have hSA : L.sumAcc 0 (NsA ++ [Nb + L.twoMul (rWord w)]) =
                    L.sumAcc 0 NsA + (Nb + L.twoMul (rWord w)) :=
                  L.sumAcc_append 0 NsA [Nb + L.twoMul (rWord w)]
                have hd_eq : L.castRight hSA
                    (L.comp diag (L.castRight (by
                      rw [hSA]; have := L.twoMul_eq (rWord w); omega) (rhoWord w Nb))) =
                    L.comp diag (L.castRight (by have := L.twoMul_eq (rWord w); omega) (rhoWord w Nb)) := by
                  rw [L.comp_castRight, L.castRight_castRight, ← L.comp_castRight]
                rw [hd_eq, hbp]
                congr 1; congr 1
                change mFoldOf (F :: rest) ⟨NsA, hNsA, L.comp (L.ofWord w) (L.id (L.sumAcc 0 NsA)), vecA⟩ =
                  mFoldOf (F :: rest) ⟨NsA, hNsA, L.ofWord w, vecA⟩
                rw [L.comp_id]) dA) u)
  right_inv := fun {N} hN =>
    QuotMod.ext_of ((mFoldFusion ((F :: rest) ++ [B])).rmod N)
      (φ := RLinMap.comp (phiToFun (F :: rest) B N) (psiToFun F rest B N))
      (ψ := { toFun := fun x => x, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl })
      (fun g => by
        rcases g with ⟨Ns', hNs', diag, vec'⟩
        let s := snocNs (F :: rest) B hNs'
        let p := snocVecSplit (F :: rest) B hNs' vec'
        have hsub : ∀ (Ns : List Nat) (Nb : Nat) (hEq : Ns' = Ns ++ [Nb])
            (hNs : mFoldAdm (F :: rest) Ns) (hNb : B.adm Nb)
            (vecA : MFamVec (F :: rest) Ns) (vB : B.Obj Nb)
            (d : L cr β N (L.sumAcc 0 (Ns ++ [Nb])))
            (hd : HEq d diag) (hvec : HEq (vecA.snoc vB) vec'),
            (phiToFun (F :: rest) B N).toFun
              ((psiToFun F rest B N).toFun (mFoldOf ((F :: rest) ++ [B]) ⟨Ns ++ [Nb], mFoldAdm_snoc hNs hNb, d, vecA.snoc vB⟩)) =
            mFoldOf ((F :: rest) ++ [B]) ⟨Ns ++ [Nb], mFoldAdm_snoc hNs hNb, d, vecA.snoc vB⟩ := by
          intro Ns Nb hEq hNs hNb vecA vB d hd hvec
          change (phiToFun (F :: rest) B N).toFun (psiGen (F :: rest) B ⟨Ns ++ [Nb], mFoldAdm_snoc hNs hNb, d, vecA.snoc vB⟩) = _
          rw [psiGen_snoc (F :: rest) B hNs hNb d vecA vB]
          dsimp only [psiSnoc]
          change (snocPullM (F :: rest) B hNb _ vB).toFun (mFoldOf (F :: rest) ⟨Ns, hNs, L.id (L.sumAcc 0 Ns), vecA⟩) = _
          rw [snocPullM_of]
          change (snocPullDiag (F :: rest) B hNb hNs _ vecA vB).toFun (L.ofWord (.nil (L.sumAcc 0 Ns))) = _
          change snocPullWord (F :: rest) B hNb hNs _ vecA vB (.nil (L.sumAcc 0 Ns)) = _
          dsimp only [snocPullWord]
          have hNb_nil : Nb + L.twoMul (rWord (Word.nil (L.sumAcc 0 Ns))) = Nb := rfl
          have hm := mFoldOf_snoc_castNb (F :: rest) B hNb_nil
            hNs (adm_add_twoMul B hNb _) hNb
            (L.comp (L.castRight (L.sumAcc_append 0 Ns [Nb]) d)
              (L.castRight (by rw [L.sumAcc_append]; rfl) (rhoWord (.nil (L.sumAcc 0 Ns)) Nb)))
            vecA (B.act (L.cdag0Pow Nb (rWord (.nil (L.sumAcc 0 Ns)))) vB)
          have hB_nil : hNb_nil ▸ B.act (L.cdag0Pow Nb (rWord (Word.nil (L.sumAcc 0 Ns)))) vB = vB := by
            dsimp [rWord, L.twoMul, L.cdag0Pow]
            exact B.act_id vB
          rw [hm, hB_nil]
          congr 1; congr 1
          apply eq_of_heq
          refine HEq.trans (L.castRight_heq _ _) ?_
          have hrho_heq : HEq (L.castRight (cr := cr) (β := β)
              (M' := L.sumAcc 0 (Ns ++ [Nb + L.twoMul (rWord (Word.nil (L.sumAcc 0 Ns)))]))
              (by rw [L.sumAcc_append]; rfl)
              (rhoWord (cr := cr) (β := β) (.nil (L.sumAcc 0 Ns)) Nb))
              (L.id (cr := cr) (β := β) (L.sumAcc 0 Ns + Nb)) := by
            refine HEq.trans (L.castRight_heq _ _) ?_
            dsimp only [rhoWord]
            exact HEq.rfl
          have hid_heq : ∀ (a b : Nat), a = b →
              HEq (L.id (cr := cr) (β := β) a) (L.id (cr := cr) (β := β) b) := by
            intro a b h; subst h; exact HEq.rfl
          refine HEq.trans (L.comp_heq rfl (L.sumAcc_append 0 Ns [Nb]).symm
            (congrArg (fun x => L.sumAcc 0 (Ns ++ [x])) hNb_nil)
            _ _ _ _
            (L.castRight_heq _ _)
            (HEq.trans hrho_heq (hid_heq _ _ (L.sumAcc_append 0 Ns [Nb]).symm))) ?_
          have hcid : L.comp d (L.id (cr := cr) (β := β) (L.sumAcc 0 (Ns ++ [Nb]))) = d := L.comp_id d
          rw [hcid]
        have hEq_s : Ns' = s.Ns ++ [s.Nb] := s.hEq
        have hvec_s : HEq (p.1.snoc p.2) vec' := snocVecSplit_snoc_heq (F :: rest) B hNs' vec'
        have hmain := hsub s.Ns s.Nb hEq_s s.hNs s.hNb p.1 p.2
          (L.castRight (congrArg (L.sumAcc 0) hEq_s) diag) (L.castRight_heq _ _) hvec_s
        have hcast_g : mFoldOf ((F :: rest) ++ [B]) ⟨Ns', hNs', diag, vec'⟩ =
            mFoldOf ((F :: rest) ++ [B]) ⟨s.Ns ++ [s.Nb], mFoldAdm_snoc s.hNs s.hNb,
              L.castRight (congrArg (L.sumAcc 0) hEq_s) diag, p.1.snoc p.2⟩ := by
          have hsub0 : ∀ (L1 L2 : List Nat) (hL : L1 = L2)
              (hA1 : mFoldAdm ((F :: rest) ++ [B]) L1) (hA2 : mFoldAdm ((F :: rest) ++ [B]) L2)
              (dx1 : L cr β N (L.sumAcc 0 L1)) (dx2 : L cr β N (L.sumAcc 0 L2)) (hdx : HEq dx1 dx2)
              (vx1 : MFamVec ((F :: rest) ++ [B]) L1) (vx2 : MFamVec ((F :: rest) ++ [B]) L2) (hvx : HEq vx1 vx2),
              mFoldOf ((F :: rest) ++ [B]) ⟨L1, hA1, dx1, vx1⟩ =
              mFoldOf ((F :: rest) ++ [B]) ⟨L2, hA2, dx2, vx2⟩ := by
            intro L1 L2 hL hA1 hA2 dx1 dx2 hdx vx1 vx2 hvx
            subst hL; rw [eq_of_heq hdx, eq_of_heq hvx]
          exact hsub0 Ns' (s.Ns ++ [s.Nb]) hEq_s hNs' _ diag _ (L.castRight_heq _ _).symm vec' _ hvec_s.symm
        change (phiToFun (F :: rest) B N).toFun ((psiToFun F rest B N).toFun (mFoldOf ((F :: rest) ++ [B]) ⟨Ns', hNs', diag, vec'⟩)) =
          mFoldOf ((F :: rest) ++ [B]) ⟨Ns', hNs', diag, vec'⟩
        rw [hcast_g]
        exact hmain)

/-! ### Step 4: Main Theorem — Iterated Binary Fusion ≃ Single m-Fold Fusion for all m ≥ 1 (and in particular m = 4 and m ≥ 4) -/

def iteratedAux (F : Family cr β) : List (Family cr β) → Family cr β
  | [] => F
  | B :: rest => iteratedAux (binFusion F B) rest

def iteratedFusion (F : Family cr β) (rest : List (Family cr β)) : Family cr β :=
  iteratedAux F rest

def iteratedAux_iso_mFold (F0 : Family cr β) (F : Family cr β) (rest : List (Family cr β))
    (pref : List (Family cr β)) (e : FamilyIso F (mFoldFusion (F0 :: pref))) :
    FamilyIso (iteratedAux F rest) (mFoldFusion ((F0 :: pref) ++ rest)) :=
  match rest with
  | [] =>
    have hNil : (F0 :: pref) ++ [] = F0 :: pref := List.append_nil _
    hNil.symm ▸ e
  | B :: rest =>
    have eStep : FamilyIso (binFusion F B) (mFoldFusion ((F0 :: pref) ++ [B])) :=
      FamilyIso.trans (binIso e (FamilyIso.refl B)) (mFoldFusion_snoc F0 pref B)
    have hAssoc : ((F0 :: pref) ++ [B]) ++ rest = (F0 :: pref) ++ (B :: rest) :=
      List.append_assoc (F0 :: pref) [B] rest
    hAssoc ▸ iteratedAux_iso_mFold F0 (binFusion F B) rest (pref ++ [B]) eStep

def iterated_eq_mFold (F : Family cr β) (rest : List (Family cr β)) :
    FamilyIso (iteratedFusion F rest) (mFoldFusion (F :: rest)) :=
  iteratedAux_iso_mFold F F rest [] (mFoldFusion_one F).symm

def iterated_eq_mFold_m4 (M₁ M₂ M₃ M₄ : Family cr β) :
    FamilyIso (binFusion (binFusion (binFusion M₁ M₂) M₃) M₄)
      (mFoldFusion [M₁, M₂, M₃, M₄]) :=
  iterated_eq_mFold M₁ [M₂, M₃, M₄]

def iterated_eq_mFold_ge4 (M₁ M₂ M₃ M₄ : Family cr β) (tail : List (Family cr β)) :
    FamilyIso (iteratedFusion M₁ (M₂ :: M₃ :: M₄ :: tail))
      (mFoldFusion (M₁ :: M₂ :: M₃ :: M₄ :: tail)) :=
  iterated_eq_mFold M₁ (M₂ :: M₃ :: M₄ :: tail)

end FinalIso

#print axioms mFoldFusion_well_defined
#print axioms mFoldFusion_one
#print axioms mFoldFusion_snoc
#print axioms iterated_eq_mFold
#print axioms iterated_eq_mFold_m4
#print axioms iterated_eq_mFold_ge4

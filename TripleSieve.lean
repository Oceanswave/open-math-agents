import SieveFour
namespace PowerfulEuclid.Three
open PowerfulCRT

structure RootData where
  p : ℕ
  lift : ℕ
  deriving DecidableEq, Repr

def RootData.rs (z : RootData) := signs ((z.lift:ℕ) : ZMod (z.p^3))
def RootData.ok (z : RootData) : Bool := decide (z.p.Prime ∧ z.p≠2 ∧ z.p^3∣z.lift^4+1)

theorem RootData.cover (z : RootData) (h : z.ok=true) : Covers (z.p^3) z.rs := by
  obtain ⟨prime,odd,div⟩ := of_decide_eq_true h
  have zero := (ZMod.natCast_eq_zero_iff (z.lift^4+1) (z.p^3)).mpr div
  push_cast at zero
  exact primeCube prime odd _ (by linear_combination zero)

structure Triple where
  a : RootData
  b : RootData
  c : RootData
  bad : List ℕ
  deriving Repr

def Triple.d (z : Triple) := z.a.p*z.b.p*z.c.p

def compose (m n : ℕ) (A B : List ℕ) : List ℕ := if h : m.Coprime n then combine m n h A B else []
theorem compose_cover {m n : ℕ} {A B : List ℕ} (mp : 0 < m) (np : 0 < n)
    (co : m.Coprime n) (ma : Covers m A) (nb : Covers n B) : Covers (m*n) (compose m n A B) := by
  simpa only [compose,dif_pos co] using product mp np co ma nb

def Triple.rs (z : Triple) :=
  compose (z.a.p^3*z.b.p^3) (z.c.p^3) (compose (z.a.p^3) (z.b.p^3) z.a.rs z.b.rs) z.c.rs

def Triple.ok (z : Triple) : Bool :=
  z.a.ok && z.b.ok && z.c.ok && decide ((z.a.p^3).Coprime (z.b.p^3) ∧
    (z.a.p^3*z.b.p^3).Coprime (z.c.p^3) ∧ 2*1325648472^2<z.d^3) &&
  !(z.rs.any (maybePowerful z.d 1325648472 3088257489493360278725196965477359217 z.bad))

theorem Triple.sound (z : Triple) (valid : z.ok=true) (pr : ∀ p∈z.bad,p.Prime) : ExcludesDivisor z.d := by
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,ab,ac,big⟩,checked⟩ := by
    simpa only [Triple.ok,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] using valid
  have pos {t : RootData} (h : t.ok=true) : 0<t.p^3 :=
    pow_pos ((of_decide_eq_true (p:=t.p.Prime ∧ t.p≠2 ∧ t.p^3∣t.lift^4+1) h).1.pos) _
  have vis := compose_cover (mul_pos (pos a) (pos b)) (pos c) ac
    (compose_cover (pos a) (pos b) ab (z.a.cover a) (z.b.cover b)) (z.c.cover c)
  have all : Covers (z.d^3) z.rs := by simpa only [Triple.d,mul_pow,Triple.rs] using vis
  exact exclude_divisor (roots:=z.rs) (bad:=z.bad) (by omega) big pr all checked

theorem batch {xs : List Triple} (tested : xs.all Triple.ok=true)
    (pr : ∀ z∈xs,∀ p∈z.bad,p.Prime) : ∀ z∈xs, ExcludesDivisor z.d := by
  intro z hz
  exact z.sound (List.all_eq_true.mp tested z hz) (pr z hz)
end PowerfulEuclid.Three

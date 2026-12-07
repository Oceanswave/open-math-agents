import FuelSieve
namespace PowerfulEuclid.Three
open PowerfulCRT

def coeff (m n c : ℕ) := m*n+1-c
def goodCoeff (m n c : ℕ) : Bool :=
  let a := coeff m n c
  decide (m.Coprime n ∧ a ≡ 1 [MOD m] ∧ c ≡ 0 [MOD m] ∧ a ≡ 0 [MOD n] ∧ c ≡ 1 [MOD n])
def fusion (m n c : ℕ) (xs ys : List ℕ) :=
  xs.flatMap fun x => ys.map fun y => (x*coeff m n c+y*c)%(m*n)

theorem fusion_covers {m n c : ℕ} {xs ys : List ℕ} (rel : goodCoeff m n c=true)
    (X : Covers m xs) (Y : Covers n ys) : Covers (m*n) (fusion m n c xs ys) := by
  obtain ⟨co,am,bm,an,bn⟩ := of_decide_eq_true rel
  intro t root
  have hx := X t ((dvd_mul_right m n).trans root)
  have hy := Y t ((dvd_mul_left n m).trans root)
  refine List.mem_flatMap.mpr ⟨t%m,hx,List.mem_map.mpr ⟨t%n,hy,?_⟩⟩
  apply (Nat.modEq_and_modEq_iff_modEq_mul co).mp
  constructor
  · have h := (((Nat.mod_modEq t m).mul am).add (bm.mul_left (t%n)))
    simpa using h
  · have h := ((an.mul_left (t%m)).add ((Nat.mod_modEq t n).mul bn))
    simpa using h

structure Coded where
  row : Entry
  first : ℕ
  last : ℕ

def Coded.data (v : Coded) :=
  let z:=v.row
  fusion (z.a.p^3*z.b.p^3) (z.c.p^3) v.last
    (fusion (z.a.p^3) (z.b.p^3) v.first z.a.rs z.b.rs) z.c.rs

def Coded.accepts (v : Coded) : Bool :=
  let z:=v.row.triple
  z.a.ok && z.b.ok && z.c.ok && goodCoeff (z.a.p^3) (z.b.p^3) v.first &&
    goodCoeff (z.a.p^3*z.b.p^3) (z.c.p^3) v.last && decide (2*1325648472^2<z.d^3) &&
    !(v.data.any (fastMaybe z.d 1325648472 3088257489493360278725196965477359217 z.bad))

theorem Coded.sound (v : Coded) (ok : v.accepts=true) : ExcludesDivisor v.row.triple.d := by
  obtain ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,first⟩,last⟩,big⟩,rest⟩ := by
    simpa only [Coded.accepts,Bool.and_eq_true] using ok
  have bigp : 2*1325648472^2<v.row.triple.d^3 := of_decide_eq_true big
  have cover := fusion_covers last (fusion_covers first (v.row.a.cover a) (v.row.b.cover b)) (v.row.c.cover c)
  apply exclude_divisor (roots:=v.data) (bad:=v.row.triple.bad) (by omega) bigp
  · intro p hp
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp hp
    exact f.property
  · simpa only [Entry.triple,Triple.d,mul_pow,Coded.data] using cover
  · have clear : ∀ t∈v.data, fastMaybe v.row.triple.d 1325648472 3088257489493360278725196965477359217 v.row.triple.bad t=false := by simpa using rest
    simpa using fun t ht => fast_clear _ (clear t ht)
end PowerfulEuclid.Three

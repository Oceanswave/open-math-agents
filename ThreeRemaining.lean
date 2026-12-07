import ThreeSmallDone
import CofactorBound4097
import PrimeBand190052to194180
open private PowerfulEuclid.Four.early from PickFour
namespace PowerfulEuclid.Three

def pairOptions : List (ℕ×ℕ) := [(17,41),(17,73),(17,89),(17,97),(17,113),(17,137),(17,193),(41,73),(41,89)]

private theorem lower_primes {a c : ℕ} (ha : Five.Good a) (hc : Five.Good c) (ac : a<c) : 17≤a ∧ 41≤c := by
  have amin : 17≤a := by
    by_contra! small
    have one:=PowerfulEuclid.Four.early ⟨a,by omega⟩ ha
    change a=17 at one
    omega
  refine ⟨amin,?_⟩
  by_contra! small
  have one:=PowerfulEuclid.Four.early ⟨c,by omega⟩ hc
  change c=17 at one
  omega

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem pairs : ∀ a c : Fin 221,Five.Good a.val → Five.Good c.val → a.val<c.val →
    a.val*c.val≤3740 → (a.val,c.val)∈pairOptions := by unfold Five.Good;decide +kernel

theorem largest_bounds {a c d : ℕ} (ha : Five.Good a) (hc : Five.Good c) (ac : a<c)
    (limit : a*c*d≤5687575723) : d≤8160079 ∧ (1520417≤d → (a,c)∈pairOptions) := by
  obtain ⟨amin,cmin⟩:=lower_primes ha hc ac
  have small:=Nat.mul_le_mul_right d (Nat.mul_le_mul amin cmin)
  constructor
  · omega
  · intro lo
    have cut:=Nat.mul_le_mul_left (a*c) lo
    have bound : a*c≤3740 := by omega
    have csmall:=Nat.mul_le_mul_right c amin
    exact pairs ⟨a,by omega⟩ ⟨c,by omega⟩ ha hc ac bound

theorem remaining_three {b k x y : ℕ} (sq : Squarefree b) (size : b.primeFactors.card=3)
    (allowed : ∀ p∈b.primeFactors,p%8=1) (mod : b%16=1) (start : 337≤k)
    (allowedK : ∀ p∈k.primeFactors,p%8=1) (xp : 0<x) (xy : x<y) (yp : y≤1325648472)
    (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) :
    4578170<b ∧ b≤5687575723 ∧ 4097≤k ∧ ∃ a c d : ℕ,
      Five.Good a ∧ Five.Good c ∧ Five.Good d ∧ a<c ∧ c<d ∧ b=a*c*d ∧ d≤8160079 ∧
      (d<1520417 ∨ (1553441≤d ∧ (a,c)∈pairOptions)) := by
  obtain ⟨kl,cap⟩:=PowerfulCofactorCharts.lower4097 start allowedK cop eq limit
  have smallLimit : x^4+y^4<3088257489493360278725196965477359217 := eq ▸ limit
  have big : 4578170<b := by
    by_contra! below
    exact below_bound below sq size allowed mod (by omega) allowedK xp xy yp cop eq smallLimit
  obtain ⟨a,c,d,ha,hc,hd,ac,cd,bd⟩:=pick_exact sq size allowed
  obtain ⟨upper,options⟩:=largest_bounds ha hc ac (bd ▸ cap)
  refine ⟨big,cap,kl,a,c,d,ha,hc,hd,ac,cd,bd,upper,?_⟩
  by_cases low : d<1520417
  · exact Or.inl low
  · refine Or.inr ⟨?_,options (by omega)⟩
    by_contra! h
    have no:=PrimeFactorBound.range1520417to1553441 hd.1 hd.2 (by omega) h
    exact no b k x y cap (bd ▸ dvd_mul_left _ _) xp xy yp cop eq smallLimit
end PowerfulEuclid.Three


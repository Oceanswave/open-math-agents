import ComplexPeriodSymbols
import CanonicalTwistWalk
open private PowerfulEuclid.TwistSymbols.digit from CanonicalTwistWalk
namespace PowerfulEuclid.TwistSymbols

def edgeIndex (c d:ℕ):ℕ:=if d%2=1 then c*d^15%64 else 64+(d*c^15%64)/2
theorem edgeIndex_lt (c d:ℕ):edgeIndex c d<96:=by unfold edgeIndex;split <;> omega

def periodWalk (x:ℕ→ℂ) : ℕ→ℕ→ℕ→ℕ→ℕ→Bool→ℂ
  | 0,_,_,_,_,_=>0
  | fuel+1,b,a,l,m,s=>if a=0 then 0 else let t:=(b/a*m+l)%64
    x (edgeIndex (if s then 64-m else m) t)+periodWalk x fuel a (b%a) m t (!s)

theorem period_walk_value {x:ℕ→ℂ} {s:ℂ} (H:ComplexRelations s x) (f b a l m:ℕ) (neg:Bool):
    periodWalk x f b a l m neg=(walk f b a l m neg:ℂ)*s:=by
  induction f generalizing b a l m neg with
  | zero=>simp [periodWalk,walk]
  | succ f ih=>
    by_cases z:a=0
    · simp [periodWalk,walk,z]
    · simp only [periodWalk,walk,if_neg z,ih,Int.cast_add,add_mul]
      congr 1
      rw [complex_symbol_unique H _ (edgeIndex_lt ..),PowerfulEuclid.TwistSymbols.digit _ (edgeIndex_lt ..),packed_edge]
      rfl

theorem cusp_path_value {x:ℕ→ℂ} {s:ℂ} (H:ComplexRelations s x) (b a:ℕ):
    x 0+periodWalk x (a+1) b a 0 1 true=(pathScore a b:ℂ)*s:=by
  have origin:x 0=2*s:=by linear_combination H.origin
  rw [origin,period_walk_value H]
  simp only [pathScore,Int.cast_add,Int.cast_ofNat,add_mul]

theorem reflected_cusp_identification {b:ℕ} [NeZero b] {x:ℕ→ℂ} {s:ℂ}
    (H:ComplexRelations s x) (V:ℕ→ZMod b→ℂ)
    (data:∀j:ZMod b,Filter.Tendsto (fun m=>(V m j+V m (-j))/2) Filter.atTop
      (nhds (x 0+periodWalk x (j.val+1) b j.val 0 1 true))):
    ∀j:ZMod b,Filter.Tendsto (fun m=>(V m j+V m (-j))/2) Filter.atTop (nhds (s*(pathScore j.val b:ℂ))):=by
  intro j
  simpa only [cusp_path_value H,mul_comm s] using data j
#print axioms period_walk_value
#print axioms cusp_path_value
#print axioms reflected_cusp_identification
end PowerfulEuclid.TwistSymbols


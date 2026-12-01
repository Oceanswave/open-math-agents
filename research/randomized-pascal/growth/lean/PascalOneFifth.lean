import PascalForms
import PascalFifthBase

namespace PascalOneFifth
open PascalCone PascalForms
abbrev Feature := ℤ × ℤ × ℤ × ℤ × ℤ

def features : List Feature := [
  (0,1,-1,-121530,9280),
  (0,2,-3,-1630,0),
  (0,2,-1,101,2563),
  (0,3,-2,0,1818),
  (0,3,-1,2551,1457),
  (1,-3,-3,23719,0),
  (1,-3,-2,493,-1874),
  (1,-3,-1,0,-2513),
  (1,-3,1,10275,0),
  (1,-3,2,40126,0),
  (1,-3,3,0,-1606),
  (1,-2,-2,2801,0),
  (1,-2,1,16898,0),
  (1,-2,3,9149,-3981),
  (1,-1,-3,0,2720),
  (1,-1,3,4069,0),
  (1,0,-3,0,72),
  (1,0,-1,14015,0),
  (1,1,-3,0,3257),
  (1,1,-2,3817,-4887),
  (1,2,-3,8627,2280),
  (1,3,-3,0,-329),
  (1,3,-2,14877,918),
  (2,-3,-3,4929,-618),
  (2,-3,-2,9989,-1826),
  (2,-3,2,6133,0),
  (2,-3,3,3376,2056),
  (2,-2,3,0,-857),
  (2,-1,-3,2118,0),
  (2,-1,-2,998,0),
  (2,-1,2,888,0),
  (2,-1,3,0,465),
  (2,0,-3,1526,-2965),
  (2,1,-3,14960,-89),
  (2,2,-3,520,-1416),
  (2,3,-3,0,302),
  (3,-2,-3,9832,-632),
  (3,-2,3,2489,0),
  (3,-1,-3,1047,0),
  (3,-1,3,3597,0)]

def linear3 (a b c : ℤ) (x y z : IVec) := plus (plus (times a x) (times b y)) (times c z)

def pairTerms (flow : Bool) (x y z : IVec) (feature : Feature) : List Term :=
  let (a,b,c,w,f) := feature
  if (if flow then f else w) = 0 then [] else
  [(if flow then f else w,linear3 a b c x y z),
   (if flow then -f else w,linear3 c b a x y z)]

def observe (flow : Bool) (x y z : IVec) : Form :=
  ⟨if flow then linear3 (-7994) 0 7994 x y z else linear3 4890 0 4890 x y z,
    features.flatMap (pairTerms flow x y z)⟩

/-- The three-site potential and transfer, in the integer units of the certificate. -/
noncomputable def observable (flow : Bool) (x y z : ℝ) : ℝ :=
  (if flow then -7994*x+7994*z else 4890*(x+z)) +
    (features.map fun (a,b,c,w,f) =>
      (if flow then (f:ℝ) else w)*|a*x+b*y+c*z| +
      (if flow then -(f:ℝ) else w)*|c*x+b*y+a*z|).sum

theorem eval_linear3 (a b c : ℤ) (x y z : IVec) (t : RVec) :
    value (linear3 a b c x y z) t = a*value x t + b*value y t + c*value z t := by
  simp only [linear3,eval_plus,eval_times]

theorem eval_observe (flow : Bool) (x y z : IVec) (t : RVec) :
    eval (observe flow x y z) t = observable flow (value x t) (value y t) (value z t) := by
  have term (l : List Feature) : termsValue (l.flatMap (pairTerms flow x y z)) t =
      (l.map fun (a,b,c,w,f) =>
        (if flow then (f:ℝ) else w)*|a*value x t+b*value y t+c*value z t| +
        (if flow then -(f:ℝ) else w)*|c*value x t+b*value y t+a*value z t|).sum := by
    induction l with
    | nil => simp [termsValue]
    | cons h ls ih =>
      obtain ⟨a,b,c,w,f⟩ := h
      cases flow
      · by_cases hw : w=0 <;> simp [termsValue,pairTerms,eval_linear3,hw] at ih ⊢ <;> linarith only [ih]
      · by_cases hf : f=0 <;> simp [termsValue,pairTerms,eval_linear3,hf] at ih ⊢ <;> linarith only [ih]
  simp only [eval,observe,observable,term]
  cases flow <;> simp [eval_linear3] <;> ring

def parent (a b c d : IVec) : Form :=
  formAdd (formAdd (observe false a b c) (formScale 2 (observe true a b c)))
    (formAdd (observe false b c d) (formScale (-2) (observe true b c d)))

noncomputable def parentValue (a b c d : ℝ) : ℝ :=
  observable false a b c + 2*observable true a b c +
    (observable false b c d - 2*observable true b c d)

theorem eval_parent (a b c d : IVec) (x : RVec) :
    eval (parent a b c d) x = parentValue (value a x) (value b x) (value c x) (value d x) := by
  simp only [parent,parentValue,eval_add,eval_scale,eval_observe]
  push_cast
  ring

def weights (i m : ℕ) : ℤ :=
  let k := (m/4)%2 + (m/2)%2 + m%2
  if i ≤ k then ((3*5^i)/(Nat.choose 3 i) * k.choose i * 4^(3-k) : ℕ) else 0

def child (rank : Fin 4 → ℕ) (mask : ℕ) : Form :=
  observe false (PascalMasks.gateVec (PascalMasks.headBit mask 0) (rank 0) (rank 1))
    (PascalMasks.gateVec (PascalMasks.headBit mask 1) (rank 1) (rank 2))
    (PascalMasks.gateVec (PascalMasks.headBit mask 2) (rank 2) (rank 3))

def children (rank : Fin 4 → ℕ) (ctrl : ℕ) : List ℕ → Form
  | [] => ⟨zero,[]⟩
  | m::ms => if weights ctrl m = 0 then children rank ctrl ms else formAdd (formScale (20000*weights ctrl m) (child rank m)) (children rank ctrl ms)

def raw (rank : Fin 4 → ℕ) (ctrl : ℕ) : Form :=
  formAdd (formScale (-3750375) (parent (PascalMasks.level (rank 0)) (PascalMasks.level (rank 1))
    (PascalMasks.level (rank 2)) (PascalMasks.level (rank 3))))
    (children rank ctrl (List.range 8))

end PascalOneFifth

import PascalForms
import PascalFifthBase

namespace Pascal199Observable
open PascalCone PascalForms
abbrev Feature := ℤ × ℤ × ℤ × ℤ × ℤ

def features : List Feature := [
  (0,1,-3,0,-196),
  (0,1,-1,-135357,9817),
  (0,2,-3,-3010,0),
  (0,2,-1,4632,4434),
  (0,3,-2,-67,1343),
  (0,3,-1,1338,905),
  (1,-3,-3,20524,0),
  (1,-3,-2,0,-1772),
  (1,-3,-1,5216,-1467),
  (1,-3,1,9171,0),
  (1,-3,2,42952,0),
  (1,-3,3,0,-2155),
  (1,-2,1,17494,0),
  (1,-2,2,0,-2659),
  (1,-2,3,8588,-5304),
  (1,-1,-3,0,1693),
  (1,-1,-1,3674,-1916),
  (1,-1,3,3503,0),
  (1,0,-3,565,921),
  (1,0,-2,0,-573),
  (1,0,-1,15619,0),
  (1,1,-3,0,3334),
  (1,1,-2,2344,-2746),
  (1,2,-3,15213,1383),
  (1,2,-2,0,-163),
  (1,3,-3,0,-685),
  (1,3,-2,15019,1676),
  (2,-3,-3,2515,0),
  (2,-3,-2,10918,-1452),
  (2,-3,2,5270,0),
  (2,-3,3,3369,5544),
  (2,-2,-3,1286,0),
  (2,-2,3,0,-1145),
  (2,-1,-3,1787,0),
  (2,-1,-2,4990,0),
  (2,-1,2,1038,0),
  (2,-1,3,0,1271),
  (2,0,-3,471,-2885),
  (2,1,-3,13311,0),
  (2,2,-3,0,-617),
  (3,-2,-3,7015,-1469),
  (3,-2,3,2944,0),
  (3,-1,-3,667,852),
  (3,-1,3,2808,0)]

def linear3 (a b c : ℤ) (x y z : IVec) := plus (plus (times a x) (times b y)) (times c z)

def pairTerms (flow : Bool) (x y z : IVec) (feature : Feature) : List Term :=
  let (a,b,c,w,f) := feature
  if (if flow then f else w) = 0 then [] else
  [(if flow then f else w,linear3 a b c x y z),
   (if flow then -f else w,linear3 c b a x y z)]

def observe (flow : Bool) (x y z : IVec) : Form :=
  ⟨if flow then linear3 (-9948) 0 9948 x y z else linear3 22758 0 22758 x y z,
    features.flatMap (pairTerms flow x y z)⟩

/-- The three-site potential and transfer, in the integer units of the certificate. -/
noncomputable def observable (flow : Bool) (x y z : ℝ) : ℝ :=
  (if flow then -9948*x+9948*z else 22758*(x+z)) +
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
  if i ≤ k then ((3*1000^i)/(Nat.choose 3 i) * k.choose i * 199^(k-i)*801^(3-k) : ℕ) else 0

def child (rank : Fin 4 → ℕ) (mask : ℕ) : Form :=
  observe false (PascalMasks.gateVec (PascalMasks.headBit mask 0) (rank 0) (rank 1))
    (PascalMasks.gateVec (PascalMasks.headBit mask 1) (rank 1) (rank 2))
    (PascalMasks.gateVec (PascalMasks.headBit mask 2) (rank 2) (rank 3))

def children (rank : Fin 4 → ℕ) (ctrl : ℕ) : List ℕ → Form
  | [] => ⟨zero,[]⟩
  | m::ms => if weights ctrl m = 0 then children rank ctrl ms else formAdd (formScale (20000*weights ctrl m) (child rank m)) (children rank ctrl ms)

def raw (rank : Fin 4 → ℕ) (ctrl : ℕ) : Form :=
  formAdd (formScale (-30003000000000) (parent (PascalMasks.level (rank 0)) (PascalMasks.level (rank 1))
    (PascalMasks.level (rank 2)) (PascalMasks.level (rank 3))))
    (children rank ctrl (List.range 8))

end Pascal199Observable

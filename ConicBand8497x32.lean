import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve136033a0 : Chart := ⟨136033,40196584,30025359,192581415546264613,39261856404093750,987310695222332153686,35484023440535148,7234180042814677,1279771,232811585862292301866556752,-7008525,-1274967021291717154818564931,187152,17,6⟩
private def box136033a0 := curve136033a0.asBox
private theorem pass136033a0 : window curve136033a0 box136033a0 qs29 0 7=true := by decide +kernel
private theorem no136033a0 {u v:ℤ} : ¬ Parameters curve136033a0 u v := by
  apply misses (b:=box136033a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass136033a0
private def shape136033o0 : Shape 136033:=primeShape curve136033a0 (by
  constructor
  · change Nat.Prime 136033;norm_num
  · decide +kernel) no136033a0
theorem viaConic136033 : PowerfulEuclid.Cube.Primitive.SquareGoal 136033:=squareGoal (by decide +kernel) (clearNorm 136033 136033 (by norm_num) (by decide) (by decide) [shape136033o0] (by decide +kernel))
private def curve136177a0 : Chart := ⟨136177,50225697,1633868,38423501,8360064,263802015459,3138004,682757,43,926409764896,-17,-366255023331,187003,13,4⟩
private def box136177a0 := curve136177a0.asBox
private theorem pass136177a0 : window curve136177a0 box136177a0 qs29 0 5=true := by decide +kernel
private theorem no136177a0 {u v:ℤ} : ¬ Parameters curve136177a0 u v := by
  apply misses (b:=box136177a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass136177a0
private def shape136177o0 : Shape 136177:=primeShape curve136177a0 (by
  constructor
  · change Nat.Prime 136177;norm_num
  · decide +kernel) no136177a0
theorem viaConic136177 : PowerfulEuclid.Cube.Primitive.SquareGoal 136177:=squareGoal (by decide +kernel) (clearNorm 136177 136177 (by norm_num) (by decide) (by decide) [shape136177o0] (by decide +kernel))
private def curve136193a0 : Chart := ⟨136193,22702561,44841656,277899471137479069921,10811043235297953,1324011544528160365345636,-101425354059421663483,-3945721391277338,-45576617,22023821060993581507115037105175,288283369,-139306112468075113259222824002928,186987,27,3⟩
private def box136193a0 := curve136193a0.asBox
private theorem pass136193a0 : window curve136193a0 box136193a0 qs29 0 4=true := by decide +kernel
private theorem no136193a0 {u v:ℤ} : ¬ Parameters curve136193a0 u v := by
  apply misses (b:=box136193a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass136193a0
private def shape136193o0 : Shape 136193:=primeShape curve136193a0 (by
  constructor
  · change Nat.Prime 136193;norm_num
  · decide +kernel) no136193a0
theorem viaConic136193 : PowerfulEuclid.Cube.Primitive.SquareGoal 136193:=squareGoal (by decide +kernel) (clearNorm 136193 136193 (by norm_num) (by decide) (by decide) [shape136193o0] (by decide +kernel))
private def curve136273a0 : Chart := ⟨136273,39113604,31634801,468037121699,38438712000,2715164483258502,-127444540851,-10466699701,-251,185571296784267464,29164,-21561758165005483347,186905,38,2⟩
private def box136273a0 := curve136273a0.asBox
private theorem pass136273a0 : window curve136273a0 box136273a0 qs29 0 3=true := by decide +kernel
private theorem no136273a0 {u v:ℤ} : ¬ Parameters curve136273a0 u v := by
  apply misses (b:=box136273a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass136273a0
private def shape136273o0 : Shape 136273:=primeShape curve136273a0 (by
  constructor
  · change Nat.Prime 136273;norm_num
  · decide +kernel) no136273a0
theorem viaConic136273 : PowerfulEuclid.Cube.Primitive.SquareGoal 136273:=squareGoal (by decide +kernel) (clearNorm 136273 136273 (by norm_num) (by decide) (by decide) [shape136273o0] (by decide +kernel))
private def curve136289a0 : Chart := ⟨136289,49048688,11213935,2366621071325336912491749264837667581159925443,1282204378047856603803229218668132373751808176,11225906437094236497679904530806532189764312359108,990418088752061130032555391487230571569384509,536595581304662960911309424609556511841249595,-134095075764207875011,-629976116470823750852245345330519115693760972038365609124921971017341,-650981960075355680884,-3058300871703601321918536161829007121598512934203855857926960935121313,186888,17,7⟩
private def box136289a0 := curve136289a0.asBox
private theorem pass136289a0 : window curve136289a0 box136289a0 qs29 0 8=true := by decide +kernel
private theorem no136289a0 {u v:ℤ} : ¬ Parameters curve136289a0 u v := by
  apply misses (b:=box136289a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass136289a0
private def curve136289a1 : Chart := ⟨136289,49048688,11213935,10784829603370148043972479473128484396249013331630119513138921243,5843079780897722602974797761420932171112646549360405658471569072,51157107303115895712714520323604389599915644940225660512193171198660,1608989159090912542908241254294870660727395005254927917494607800,871729305786146438744306447668999298678403016376772786781980307,-316246158326854972081015965496,-2413632070933501249373883844432750002350399755871179689759567237895809035446461050157711441564891,-1206568909072265565999354846747,-9208691830868538141880517603497085704715646710940454109297252300131983075161367434197869405098981,186888,13,9⟩
private def box136289a1 := curve136289a1.asBox
private theorem pass136289a1 : window curve136289a1 box136289a1 qs29 0 10=true := by decide +kernel
private theorem no136289a1 {u v:ℤ} : ¬ Parameters curve136289a1 u v := by
  apply misses (b:=box136289a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass136289a1
private def shape136289o0 : Shape 136289:=doubleShape curve136289a0 curve136289a1 17 8017 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no136289a0 no136289a1
private def shape136289o1 : Shape 136289:=badShape 136289 17 16098680 47669263 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic136289 : PowerfulEuclid.Cube.Primitive.SquareGoal 136289:=squareGoal (by decide +kernel) (clearNorm 136289 17 (by norm_num) (by decide) (by decide) [shape136289o0,shape136289o1] (by decide +kernel))
private def curve136337a0 : Chart := ⟨136337,50249617,3029492,473058491946679,109225523378304,3214423806451838159,87571130070097,20219492256391,-119843,-71311885445579486363627,-261241,-155449949230982457023942,186839,10,6⟩
private def box136337a0 := curve136337a0.asBox
private theorem pass136337a0 : window curve136337a0 box136337a0 qs29 0 7=true := by decide +kernel
private theorem no136337a0 {u v:ℤ} : ¬ Parameters curve136337a0 u v := by
  apply misses (b:=box136337a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass136337a0
private def shape136337o0 : Shape 136337:=primeShape curve136337a0 (by
  constructor
  · change Nat.Prime 136337;norm_num
  · decide +kernel) no136337a0
theorem viaConic136337 : PowerfulEuclid.Cube.Primitive.SquareGoal 136337:=squareGoal (by decide +kernel) (clearNorm 136337 136337 (by norm_num) (by decide) (by decide) [shape136337o0] (by decide +kernel))
private def curve136417a0 : Chart := ⟨136417,49960017,6531632,28256499298313,16193557369728,144260471811239343,6863260039058,3933275456825,-16994,-595463382542139784287,87037,3049743817013076403730,186757,21,5⟩
private def box136417a0 := curve136417a0.asBox
private theorem pass136417a0 : window curve136417a0 box136417a0 qs29 0 6=true := by decide +kernel
private theorem no136417a0 {u v:ℤ} : ¬ Parameters curve136417a0 u v := by
  apply misses (b:=box136417a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass136417a0
private def shape136417o0 : Shape 136417:=primeShape curve136417a0 (by
  constructor
  · change Nat.Prime 136417;norm_num
  · decide +kernel) no136417a0
theorem viaConic136417 : PowerfulEuclid.Cube.Primitive.SquareGoal 136417:=squareGoal (by decide +kernel) (clearNorm 136417 136417 (by norm_num) (by decide) (by decide) [shape136417o0] (by decide +kernel))
private def ws : Array ℕ:=#[23,3,5,307,3,0,37,3,11,13,3,7,5,3,0,0,3,5,7,3,0,0,3,23,0,3,31,5,3,0,11,3]
private def accepted : List ℕ:=[136033,136177,136193,136273,136289,136337,136417]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(8497+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange8497 {b : ℕ} (lo : 135953≤b) (hi : b<136465) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-8497,by omega⟩
  have eq : 16*(8497+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic136033
  · exact viaConic136177
  · exact viaConic136193
  · exact viaConic136273
  · exact viaConic136289
  · exact viaConic136337
  · exact viaConic136417
#print axioms conicRange8497
end PrimeQuartic191889.AllSmall

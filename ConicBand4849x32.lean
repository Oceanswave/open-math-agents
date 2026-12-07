import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve77617a0 : Chart := ⟨77617,17903863,12126312,55326357291007,970994686103,231266207287426104,18888804333283,331504359450,67762,5350209456626693420511,-62769,-4955982665550026848559,285076,16,11⟩
private def box77617a0 := curve77617a0.asBox
private theorem pass77617a0 : window curve77617a0 box77617a0 qs29 0 12=true := by decide +kernel
private theorem no77617a0 {u v:ℤ} : ¬ Parameters curve77617a0 u v := by
  apply misses (b:=box77617a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass77617a0
private def shape77617o0 : Shape 77617:=primeShape curve77617a0 (by
  constructor
  · change Nat.Prime 77617;norm_num
  · decide +kernel) no77617a0
theorem viaConic77617 : PowerfulEuclid.Cube.Primitive.SquareGoal 77617:=squareGoal (by decide +kernel) (clearNorm 77617 77617 (by norm_num) (by decide) (by decide) [shape77617o0] (by decide +kernel))
private def curve77681a0 : Chart := ⟨77681,21650020,173279,981733316135759,35471392768,4567962758414015338,-239372805768090,-8648873041,292683,-325987789699175741294279,416896,-464335152962172623085795,284899,11,10⟩
private def box77681a0 := curve77681a0.asBox
private theorem pass77681a0 : window curve77681a0 box77681a0 qs29 0 11=true := by decide +kernel
private theorem no77681a0 {u v:ℤ} : ¬ Parameters curve77681a0 u v := by
  apply misses (b:=box77681a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass77681a0
private def shape77681o0 : Shape 77681:=primeShape curve77681a0 (by
  constructor
  · change Nat.Prime 77681;norm_num
  · decide +kernel) no77681a0
theorem viaConic77681 : PowerfulEuclid.Cube.Primitive.SquareGoal 77681:=squareGoal (by decide +kernel) (clearNorm 77681 77681 (by norm_num) (by decide) (by decide) [shape77681o0] (by decide +kernel))
private def curve77713a0 : Chart := ⟨77713,20140164,7981649,185832010056599,22642255944000,786141029967960942,-92387063447306,-11256680352601,138676,-54199141606820467152243,184225,-72001188832361047053001,284811,14,13⟩
private def box77713a0 := curve77713a0.asBox
private theorem pass77713a0 : window curve77713a0 box77713a0 qs29 0 14=true := by decide +kernel
private theorem no77713a0 {u v:ℤ} : ¬ Parameters curve77713a0 u v := by
  apply misses (b:=box77713a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass77713a0
private def shape77713o0 : Shape 77713:=primeShape curve77713a0 (by
  constructor
  · change Nat.Prime 77713;norm_num
  · decide +kernel) no77713a0
theorem viaConic77713 : PowerfulEuclid.Cube.Primitive.SquareGoal 77713:=squareGoal (by decide +kernel) (clearNorm 77713 77713 (by norm_num) (by decide) (by decide) [shape77713o0] (by decide +kernel))
private def curve77761a0 : Chart := ⟨77761,21651705,1186084,2898997855,1470431232,11182055468715,-506143993,-256726625,545,-1064006638135708,-293,572025587107821,284680,19,11⟩
private def box77761a0 := curve77761a0.asBox
private theorem pass77761a0 : window curve77761a0 box77761a0 qs29 0 12=true := by decide +kernel
private theorem no77761a0 {u v:ℤ} : ¬ Parameters curve77761a0 u v := by
  apply misses (b:=box77761a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass77761a0
private def shape77761o0 : Shape 77761:=primeShape curve77761a0 (by
  constructor
  · change Nat.Prime 77761;norm_num
  · decide +kernel) no77761a0
theorem viaConic77761 : PowerfulEuclid.Cube.Primitive.SquareGoal 77761:=squareGoal (by decide +kernel) (clearNorm 77761 77761 (by norm_num) (by decide) (by decide) [shape77761o0] (by decide +kernel))
private def shape77953o0 : Shape 77953:=badShape 77953 137 7792289 20321784 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve77953a0 : Chart := ⟨77953,16884944,13732929,834319088239178273249812589038352692041243021,10370446654358162734029676975980684253170400,3393221913974771313276601211605725141349997126348,363461405705019119697803829264634516218661277,4517764452371463987157516103411610596934181,-75199352961888974667,-111161011245450293859536028056198920104756785713164584401771990779083,-382108941541852383773,-564840183787852540888295140570366788954392489023074507706537193084474,284153,15,13⟩
private def box77953a0 := curve77953a0.asBox
private theorem pass77953a0 : window curve77953a0 box77953a0 qs29 0 14=true := by decide +kernel
private theorem no77953a0 {u v:ℤ} : ¬ Parameters curve77953a0 u v := by
  apply misses (b:=box77953a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass77953a0
private def curve77953a1 : Chart := ⟨77953,16884944,13732929,1112577164671738168054825817384049313704164223141969877569403610317,13829147981542625080740223007993119957431868375279567727074991200,4524912913259152064462181693706661585415723179382085335843456607553196,-313931798517145602026338259811062658033870555674424475024376382904,-3902119723162165684442627622753103184215673047487389543582314747,-1041857721429533016305991285345,1330221019572198549752719066253501674248196714691196262171550613447388892035501283655088610355178324,-45808324940370804664224399398981,58487061576378622568176815078109040729327914005142392149055552425422745772841367674184026534990594501,284153,45,4⟩
private def box77953a1 := curve77953a1.asBox
private theorem pass77953a1 : window curve77953a1 box77953a1 qs29 0 5=true := by decide +kernel
private theorem no77953a1 {u v:ℤ} : ¬ Parameters curve77953a1 u v := by
  apply misses (b:=box77953a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass77953a1
private def shape77953o1 : Shape 77953:=doubleShape curve77953a0 curve77953a1 137 569 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no77953a0 no77953a1
theorem viaConic77953 : PowerfulEuclid.Cube.Primitive.SquareGoal 77953:=squareGoal (by decide +kernel) (clearNorm 77953 137 (by norm_num) (by decide) (by decide) [shape77953o0,shape77953o1] (by decide +kernel))
private def curve77969a0 : Chart := ⟨77969,12453145,17857928,8627168203605183375481,186791290235515295145,29476654812233985010858900,-4230966901906448930360,-91606857302330903279,527541761,-7626168605292832409811927470599119,1144711228,-16547999560360502886204701325847171,284110,27,8⟩
private def box77969a0 := curve77969a0.asBox
private theorem pass77969a0 : window curve77969a0 box77969a0 qs29 0 9=true := by decide +kernel
private theorem no77969a0 {u v:ℤ} : ¬ Parameters curve77969a0 u v := by
  apply misses (b:=box77969a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass77969a0
private def shape77969o0 : Shape 77969:=primeShape curve77969a0 (by
  constructor
  · change Nat.Prime 77969;norm_num
  · decide +kernel) no77969a0
theorem viaConic77969 : PowerfulEuclid.Cube.Primitive.SquareGoal 77969:=squareGoal (by decide +kernel) (clearNorm 77969 77969 (by norm_num) (by decide) (by decide) [shape77969o0] (by decide +kernel))
private def curve78017a0 : Chart := ⟨78017,15755852,15053753,174080623,15755852,625281115382,44893545,4063267,-14,-2257547081933,271,43699661371703,283979,24,9⟩
private def box78017a0 := curve78017a0.asBox
private theorem pass78017a0 : window curve78017a0 box78017a0 qs29 0 10=true := by decide +kernel
private theorem no78017a0 {u v:ℤ} : ¬ Parameters curve78017a0 u v := by
  apply misses (b:=box78017a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass78017a0
private def shape78017o0 : Shape 78017:=primeShape curve78017a0 (by
  constructor
  · change Nat.Prime 78017;norm_num
  · decide +kernel) no78017a0
theorem viaConic78017 : PowerfulEuclid.Cube.Primitive.SquareGoal 78017:=squareGoal (by decide +kernel) (clearNorm 78017 78017 (by norm_num) (by decide) (by decide) [shape78017o0] (by decide +kernel))
private def curve78049a0 : Chart := ⟨78049,21786193,899280,10930397998829911729,542410148778157881,50850781700267371430140,3075218187775537876,152604649431355333,-195957,-2803485887343559933513094921,-67973533,-972472738806890049746271700142,283891,16,8⟩
private def box78049a0 := curve78049a0.asBox
private theorem pass78049a0 : window curve78049a0 box78049a0 qs29 0 9=true := by decide +kernel
private theorem no78049a0 {u v:ℤ} : ¬ Parameters curve78049a0 u v := by
  apply misses (b:=box78049a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass78049a0
private def shape78049o0 : Shape 78049:=primeShape curve78049a0 (by
  constructor
  · change Nat.Prime 78049;norm_num
  · decide +kernel) no78049a0
theorem viaConic78049 : PowerfulEuclid.Cube.Primitive.SquareGoal 78049:=squareGoal (by decide +kernel) (clearNorm 78049 78049 (by norm_num) (by decide) (by decide) [shape78049o0] (by decide +kernel))
private def ws : Array ℕ:=#[5,3,0,29,3,5,0,3,0,19,3,0,7,3,23,5,3,13,43,3,5,67,3,0,0,3,7,0,3,0,5,3]
private def accepted : List ℕ:=[77617,77681,77713,77761,77953,77969,78017,78049]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(4849+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange4849 {b : ℕ} (lo : 77585≤b) (hi : b<78097) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-4849,by omega⟩
  have eq : 16*(4849+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic77617
  · exact viaConic77681
  · exact viaConic77713
  · exact viaConic77761
  · exact viaConic77953
  · exact viaConic77969
  · exact viaConic78017
  · exact viaConic78049
#print axioms conicRange4849
end PrimeQuartic191889.AllSmall

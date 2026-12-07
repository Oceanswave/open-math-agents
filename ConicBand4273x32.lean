import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def shape68401o0 : Shape 68401:=badShape 68401 73 1007776 17860905 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape68401o1 : Shape 68401:=badShape 68401 73 10657449 14368240 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic68401 : PowerfulEuclid.Cube.Primitive.SquareGoal 68401:=squareGoal (by decide +kernel) (clearNorm 68401 73 (by norm_num) (by decide) (by decide) [shape68401o0,shape68401o1] (by decide +kernel))
private def curve68449a0 : Chart := ⟨68449,16471520,7027857,226686646796830529,90365342622230120,651144129951405030660,96946794263688776,38646432877966849,-5151575,-1434579667513742741538998106,794571,221267360175492365710949227,313258,21,15⟩
private def box68449a0 := curve68449a0.asBox
private theorem pass68449a0 : window curve68449a0 box68449a0 qs29 0 16=true := by decide +kernel
private theorem no68449a0 {u v:ℤ} : ¬ Parameters curve68449a0 u v := by
  apply misses (b:=box68449a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤15 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass68449a0
private def shape68449o0 : Shape 68449:=primeShape curve68449a0 (by
  constructor
  · change Nat.Prime 68449;norm_num
  · decide +kernel) no68449a0
theorem viaConic68449 : PowerfulEuclid.Cube.Primitive.SquareGoal 68449:=squareGoal (by decide +kernel) (clearNorm 68449 68449 (by norm_num) (by decide) (by decide) [shape68449o0] (by decide +kernel))
private def curve68737a0 : Chart := ⟨68737,17943668,1670823,529700975722977991837989533,95453010151383521330758,2243773895794923087075638682216,-133742001937658065155091247,-24100534553853660169325,-288026461148,163173085695540130472551539915587524136043,180801312531,-102427769816356167045359054571622574750884,312273,12,12⟩
private def box68737a0 := curve68737a0.asBox
private theorem pass68737a0 : window curve68737a0 box68737a0 qs29 0 13=true := by decide +kernel
private theorem no68737a0 {u v:ℤ} : ¬ Parameters curve68737a0 u v := by
  apply misses (b:=box68737a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass68737a0
private def shape68737o0 : Shape 68737:=primeShape curve68737a0 (by
  constructor
  · change Nat.Prime 68737;norm_num
  · decide +kernel) no68737a0
theorem viaConic68737 : PowerfulEuclid.Cube.Primitive.SquareGoal 68737:=squareGoal (by decide +kernel) (clearNorm 68737 68737 (by norm_num) (by decide) (by decide) [shape68737o0] (by decide +kernel))
private def shape68833o0 : Shape 68833:=badShape 68833 17 11974284 13518359 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve68833a0 : Chart := ⟨68833,12243124,13275369,6582780574703076077193744039516293212609,2327663620569981815051593627453389228120,7574574258597277730441140504062281270749598,525532919820955357466245036926380005244,185827834453427096998397035124492714209,-612610860879844794,-370453298937792952587910808943575083445154422021055473351975,89022156996100747,53832789856841823567236765285086358626998250395320269838979,311947,29,25⟩
private def box68833a0 := curve68833a0.asBox
private theorem pass68833a0 : window curve68833a0 box68833a0 qs29 0 26=true := by decide +kernel
private theorem no68833a0 {u v:ℤ} : ¬ Parameters curve68833a0 u v := by
  apply misses (b:=box68833a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤25 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass68833a0
private def curve68833a1 : Chart := ⟨68833,12243124,13275369,337239190205338807992105343798140650827859527448849682137,119247388754083249341975659508748261882440150088192708200,388049284515122627771151916887160953914108215722588975034534,109092212503498589390040320820353285875013857339981995206,38574880536650671415610472744296559982271080677031203673,-65788255186184948383175286,-8258305930627548161486134170232686384571425350044763356488745546895821971692654970605,-113659165042775152016493895,-14267473032785815818424324442611380214197140014294256155314517698095218131503366756666,311947,56,13⟩
private def box68833a1 := curve68833a1.asBox
private theorem pass68833a1 : window curve68833a1 box68833a1 qs29 0 14=true := by decide +kernel
private theorem no68833a1 {u v:ℤ} : ¬ Parameters curve68833a1 u v := by
  apply misses (b:=box68833a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass68833a1
private def shape68833o1 : Shape 68833:=doubleShape curve68833a0 curve68833a1 17 4049 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no68833a0 no68833a1
theorem viaConic68833 : PowerfulEuclid.Cube.Primitive.SquareGoal 68833:=squareGoal (by decide +kernel) (clearNorm 68833 17 (by norm_num) (by decide) (by decide) [shape68833o0,shape68833o1] (by decide +kernel))
private def ws : Array ℕ:=#[7,3,0,31,3,0,5,3,11,131,3,5,37,3,7,19,3,83,71,3,149,5,3,0,197,3,5,107,3,0,11,3]
private def accepted : List ℕ:=[68401,68449,68737,68833]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(4273+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange4273 {b : ℕ} (lo : 68369≤b) (hi : b<68881) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-4273,by omega⟩
  have eq : 16*(4273+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact viaConic68401
  · exact viaConic68449
  · exact viaConic68737
  · exact viaConic68833
#print axioms conicRange4273
end PrimeQuartic191889.AllSmall

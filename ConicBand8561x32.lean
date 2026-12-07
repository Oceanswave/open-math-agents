import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve136993a0 : Chart := ⟨136993,46894159,19284624,2441161614450922481,859784569858499103,12799900527592155940352,-781511477014202897,-275250727000830190,-4864997,19935539785376744761651781366,22443166,-91966475766134008967607043415,186167,17,6⟩
private def box136993a0 := curve136993a0.asBox
private theorem pass136993a0 : window curve136993a0 box136993a0 qs29 0 7=true := by decide +kernel
private theorem no136993a0 {u v:ℤ} : ¬ Parameters curve136993a0 u v := by
  apply misses (b:=box136993a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass136993a0
private def shape136993o0 : Shape 136993:=primeShape curve136993a0 (by
  constructor
  · change Nat.Prime 136993;norm_num
  · decide +kernel) no136993a0
theorem viaConic136993 : PowerfulEuclid.Cube.Primitive.SquareGoal 136993:=squareGoal (by decide +kernel) (clearNorm 136993 136993 (by norm_num) (by decide) (by decide) [shape136993o0] (by decide +kernel))
private def curve137089a0 : Chart := ⟨137089,48371687,15380100,12554805430695353,3908496457367203,73322158326316426800,-1541653719240940,-479939584360923,-340481,3065525765471873694880634,-1590892,14323619867431898068309367,186070,12,7⟩
private def box137089a0 := curve137089a0.asBox
private theorem pass137089a0 : window curve137089a0 box137089a0 qs29 0 8=true := by decide +kernel
private theorem no137089a0 {u v:ℤ} : ¬ Parameters curve137089a0 u v := by
  apply misses (b:=box137089a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass137089a0
private def shape137089o0 : Shape 137089:=primeShape curve137089a0 (by
  constructor
  · change Nat.Prime 137089;norm_num
  · decide +kernel) no137089a0
theorem viaConic137089 : PowerfulEuclid.Cube.Primitive.SquareGoal 137089:=squareGoal (by decide +kernel) (clearNorm 137089 137089 (by norm_num) (by decide) (by decide) [shape137089o0] (by decide +kernel))
private def curve137153a0 : Chart := ⟨137153,40463696,30702881,603981315,634114,3838926433342,-181071334,-190105,-157,180690633243938,-206,237084525148097,186004,14,5⟩
private def box137153a0 := curve137153a0.asBox
private theorem pass137153a0 : window curve137153a0 box137153a0 qs29 0 6=true := by decide +kernel
private theorem no137153a0 {u v:ℤ} : ¬ Parameters curve137153a0 u v := by
  apply misses (b:=box137153a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass137153a0
private def shape137153o0 : Shape 137153:=primeShape curve137153a0 (by
  constructor
  · change Nat.Prime 137153;norm_num
  · decide +kernel) no137153a0
theorem viaConic137153 : PowerfulEuclid.Cube.Primitive.SquareGoal 137153:=squareGoal (by decide +kernel) (clearNorm 137153 137153 (by norm_num) (by decide) (by decide) [shape137153o0] (by decide +kernel))
private def curve137201a0 : Chart := ⟨137201,18733385,47241376,58179547787590708025077,1001430437386811989,251802256936903253252561968,-27862384735247517126126,-479588466963125969,1529235574,-184408932694430112590878738574534509,1026475779,-123781650165871513255014012296860588,185956,11,9⟩
private def box137201a0 := curve137201a0.asBox
private theorem pass137201a0 : window curve137201a0 box137201a0 qs29 0 10=true := by decide +kernel
private theorem no137201a0 {u v:ℤ} : ¬ Parameters curve137201a0 u v := by
  apply misses (b:=box137201a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass137201a0
private def shape137201o0 : Shape 137201:=primeShape curve137201a0 (by
  constructor
  · change Nat.Prime 137201;norm_num
  · decide +kernel) no137201a0
theorem viaConic137201 : PowerfulEuclid.Cube.Primitive.SquareGoal 137201:=squareGoal (by decide +kernel) (clearNorm 137201 137201 (by norm_num) (by decide) (by decide) [shape137201o0] (by decide +kernel))
private def shape137377o0 : Shape 137377:=badShape 137377 17 28113993 42452828 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve137377a0 : Chart := ⟨137377,39404233,32248188,43327421147323533470696188605697559800844701,7684547281099453394388257534313465228306144,223989111827886869697982778271093297772103317001,-1108696996655702741832001762633559401017225,-196638393553224580878986985553534870205099,-19223992211512871130,110184503754056213548038939096965842276149468108980155327900246781,122353171882393150699,-701281158370552900213197359536975135584810387320523319410761607584,185777,25,4⟩
private def box137377a0 := curve137377a0.asBox
private theorem pass137377a0 : window curve137377a0 box137377a0 qs29 0 5=true := by decide +kernel
private theorem no137377a0 {u v:ℤ} : ¬ Parameters curve137377a0 u v := by
  apply misses (b:=box137377a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass137377a0
private def curve137377a1 : Chart := ⟨137377,39404233,32248188,9878602556436493218817545038662492084239566082454840623770909,1752068005082940871187980153388083322509841037309826563707808,51069261791720440223104151073708819852562060031707614163308884617,-1611580323298410737288263022036623881720364415496534535077287,-285829732084182925636452892162787848757881712989440830474155,-21278250795775749253308774928,177276817596008507158572568271263600243831330267031185663037108031767462197014791356638475823,-17380733329743572176307554959,144805187313306329082288840995627103529106054512964606499624310932646089065261342008038070052,185777,11,9⟩
private def box137377a1 := curve137377a1.asBox
private theorem pass137377a1 : window curve137377a1 box137377a1 qs29 0 10=true := by decide +kernel
private theorem no137377a1 {u v:ℤ} : ¬ Parameters curve137377a1 u v := by
  apply misses (b:=box137377a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass137377a1
private def shape137377o1 : Shape 137377:=doubleShape curve137377a0 curve137377a1 17 8081 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no137377a0 no137377a1
theorem viaConic137377 : PowerfulEuclid.Cube.Primitive.SquareGoal 137377:=squareGoal (by decide +kernel) (clearNorm 137377 17 (by norm_num) (by decide) (by decide) [shape137377o0,shape137377o1] (by decide +kernel))
private def curve137393a0 : Chart := ⟨137393,46453759,20870876,1019525127714272,495029390625,6947260000633572191,120911391712191,58708403483,93500,77036128587804477564947,-667283,-549785015962095563668134,185761,17,4⟩
private def box137393a0 := curve137393a0.asBox
private theorem pass137393a0 : window curve137393a0 box137393a0 qs29 0 5=true := by decide +kernel
private theorem no137393a0 {u v:ℤ} : ¬ Parameters curve137393a0 u v := by
  apply misses (b:=box137393a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass137393a0
private def shape137393o0 : Shape 137393:=primeShape curve137393a0 (by
  constructor
  · change Nat.Prime 137393;norm_num
  · decide +kernel) no137393a0
theorem viaConic137393 : PowerfulEuclid.Cube.Primitive.SquareGoal 137393:=squareGoal (by decide +kernel) (clearNorm 137393 137393 (by norm_num) (by decide) (by decide) [shape137393o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,0,19,3,43,23,3,0,5,3,7,0,3,5,0,3,37,7,3,107,251,3,191,5,3,0,0,3,5,167,3,7]
private def accepted : List ℕ:=[136993,137089,137153,137201,137377,137393]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(8561+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange8561 {b : ℕ} (lo : 136977≤b) (hi : b<137489) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-8561,by omega⟩
  have eq : 16*(8561+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic136993
  · exact viaConic137089
  · exact viaConic137153
  · exact viaConic137201
  · exact viaConic137377
  · exact viaConic137393
#print axioms conicRange8561
end PrimeQuartic191889.AllSmall

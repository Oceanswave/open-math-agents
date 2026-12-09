import FareyChordOscillation
namespace MinkowskiSeparation.ChordOscillation
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord0 : clear ⟨1,2,5,11⟩ [⟨8,34,36⟩,⟨12,52,56⟩,⟨16,72,80⟩,⟨16,80,96⟩,⟨0,32,64⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord1 : clear ⟨5,11,9,20⟩ [⟨40,178,198⟩,⟨16,68,72⟩,⟨24,104,112⟩,⟨32,144,160⟩,⟨32,160,192⟩,⟨0,64,128⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord2 : clear ⟨9,20,4,9⟩ [⟨40,178,198⟩,⟨16,68,72⟩,⟨24,104,112⟩,⟨32,144,160⟩,⟨32,160,192⟩,⟨0,64,128⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord3 : clear ⟨5,11,4,9⟩ [⟨8,34,36⟩,⟨12,52,56⟩,⟨16,72,80⟩,⟨16,80,96⟩,⟨0,32,64⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord1,chord2⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord4 : clear ⟨1,2,4,9⟩ [⟨6,26,28⟩,⟨8,36,40⟩,⟨8,40,48⟩,⟨0,16,32⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord0,chord3⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord5 : clear ⟨4,9,11,25⟩ [⟨56,254,288⟩,⟨48,220,252⟩,⟨24,104,112⟩,⟨32,144,160⟩,⟨32,160,192⟩,⟨0,64,128⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord6 : clear ⟨11,25,7,16⟩ [⟨56,254,288⟩,⟨48,220,252⟩,⟨24,104,112⟩,⟨32,144,160⟩,⟨32,160,192⟩,⟨0,64,128⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord7 : clear ⟨4,9,7,16⟩ [⟨24,110,126⟩,⟨12,52,56⟩,⟨16,72,80⟩,⟨16,80,96⟩,⟨0,32,64⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord5,chord6⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord8 : clear ⟨7,16,10,23⟩ [⟨42,194,224⟩,⟨48,220,252⟩,⟨24,104,112⟩,⟨32,144,160⟩,⟨32,160,192⟩,⟨0,64,128⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord9 : clear ⟨10,23,13,30⟩ [⟨60,278,322⟩,⟨84,388,448⟩,⟨96,440,504⟩,⟨48,208,224⟩,⟨64,288,320⟩,⟨64,320,384⟩,⟨0,128,256⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord10 : clear ⟨13,30,3,7⟩ [⟨60,278,322⟩,⟨84,388,448⟩,⟨96,440,504⟩,⟨48,208,224⟩,⟨64,288,320⟩,⟨64,320,384⟩,⟨0,128,256⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord11 : clear ⟨10,23,3,7⟩ [⟨42,194,224⟩,⟨48,220,252⟩,⟨24,104,112⟩,⟨32,144,160⟩,⟨32,160,192⟩,⟨0,64,128⟩] 28=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord9,chord10⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord12 : clear ⟨7,16,3,7⟩ [⟨24,110,126⟩,⟨12,52,56⟩,⟨16,72,80⟩,⟨16,80,96⟩,⟨0,32,64⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord8,chord11⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord13 : clear ⟨4,9,3,7⟩ [⟨6,26,28⟩,⟨8,36,40⟩,⟨8,40,48⟩,⟨0,16,32⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord7,chord12⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord14 : clear ⟨1,2,3,7⟩ [⟨4,18,20⟩,⟨4,20,24⟩,⟨0,8,16⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord4,chord13⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord15 : clear ⟨3,7,5,12⟩ [⟨12,58,70⟩,⟨8,36,40⟩,⟨8,40,48⟩,⟨0,16,32⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord16 : clear ⟨5,12,7,17⟩ [⟨20,98,120⟩,⟨24,116,140⟩,⟨16,72,80⟩,⟨16,80,96⟩,⟨0,32,64⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord17 : clear ⟨7,17,9,22⟩ [⟨28,138,170⟩,⟨40,196,240⟩,⟨48,232,280⟩,⟨32,144,160⟩,⟨32,160,192⟩,⟨0,64,128⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord18 : clear ⟨9,22,2,5⟩ [⟨28,138,170⟩,⟨40,196,240⟩,⟨48,232,280⟩,⟨32,144,160⟩,⟨32,160,192⟩,⟨0,64,128⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord19 : clear ⟨7,17,2,5⟩ [⟨20,98,120⟩,⟨24,116,140⟩,⟨16,72,80⟩,⟨16,80,96⟩,⟨0,32,64⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord17,chord18⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord20 : clear ⟨5,12,2,5⟩ [⟨12,58,70⟩,⟨8,36,40⟩,⟨8,40,48⟩,⟨0,16,32⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord16,chord19⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord21 : clear ⟨3,7,2,5⟩ [⟨4,18,20⟩,⟨4,20,24⟩,⟨0,8,16⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord15,chord20⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord22 : clear ⟨1,2,2,5⟩ [⟨2,10,12⟩,⟨0,4,8⟩] 32=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord14,chord21⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord23 : clear ⟨2,5,5,13⟩ [⟨12,62,80⟩,⟨8,44,60⟩,⟨8,40,48⟩,⟨0,16,32⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord24 : clear ⟨5,13,3,8⟩ [⟨12,62,80⟩,⟨8,44,60⟩,⟨8,40,48⟩,⟨0,16,32⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord25 : clear ⟨2,5,3,8⟩ [⟨4,22,30⟩,⟨4,20,24⟩,⟨0,8,16⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord23,chord24⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord26 : clear ⟨3,8,4,11⟩ [⟨6,34,48⟩,⟨8,44,60⟩,⟨8,40,48⟩,⟨0,16,32⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord27 : clear ⟨4,11,9,25⟩ [⟨40,222,308⟩,⟨16,92,132⟩,⟨24,136,192⟩,⟨32,176,240⟩,⟨32,160,192⟩,⟨0,64,128⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord28 : clear ⟨9,25,5,14⟩ [⟨40,222,308⟩,⟨16,92,132⟩,⟨24,136,192⟩,⟨32,176,240⟩,⟨32,160,192⟩,⟨0,64,128⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord29 : clear ⟨4,11,5,14⟩ [⟨8,46,66⟩,⟨12,68,96⟩,⟨16,88,120⟩,⟨16,80,96⟩,⟨0,32,64⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord27,chord28⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord30 : clear ⟨5,14,1,3⟩ [⟨8,46,66⟩,⟨12,68,96⟩,⟨16,88,120⟩,⟨16,80,96⟩,⟨0,32,64⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord31 : clear ⟨4,11,1,3⟩ [⟨6,34,48⟩,⟨8,44,60⟩,⟨8,40,48⟩,⟨0,16,32⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord29,chord30⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord32 : clear ⟨3,8,1,3⟩ [⟨4,22,30⟩,⟨4,20,24⟩,⟨0,8,16⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord26,chord31⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord33 : clear ⟨2,5,1,3⟩ [⟨2,10,12⟩,⟨0,4,8⟩] 32=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord25,chord32⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord34 : clear ⟨1,2,1,3⟩ [⟨0,2,4⟩] 33=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord22,chord33⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord35 : clear ⟨1,3,5,16⟩ [⟨8,50,78⟩,⟨12,76,120⟩,⟨16,104,168⟩,⟨16,112,192⟩,⟨0,32,96⟩,⟨0,64,128⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord36 : clear ⟨5,16,9,29⟩ [⟨40,258,416⟩,⟨16,100,156⟩,⟨24,152,240⟩,⟨32,208,336⟩,⟨32,224,384⟩,⟨0,64,192⟩,⟨0,128,256⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord37 : clear ⟨9,29,4,13⟩ [⟨40,258,416⟩,⟨16,100,156⟩,⟨24,152,240⟩,⟨32,208,336⟩,⟨32,224,384⟩,⟨0,64,192⟩,⟨0,128,256⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord38 : clear ⟨5,16,4,13⟩ [⟨8,50,78⟩,⟨12,76,120⟩,⟨16,104,168⟩,⟨16,112,192⟩,⟨0,32,96⟩,⟨0,64,128⟩] 28=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord36,chord37⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord39 : clear ⟨1,3,4,13⟩ [⟨6,38,60⟩,⟨8,52,84⟩,⟨8,56,96⟩,⟨0,16,48⟩,⟨0,32,64⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord35,chord38⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord40 : clear ⟨4,13,3,10⟩ [⟨6,38,60⟩,⟨8,52,84⟩,⟨8,56,96⟩,⟨0,16,48⟩,⟨0,32,64⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord41 : clear ⟨1,3,3,10⟩ [⟨4,26,42⟩,⟨4,28,48⟩,⟨0,8,24⟩,⟨0,16,32⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord39,chord40⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord42 : clear ⟨3,10,2,7⟩ [⟨4,26,42⟩,⟨4,28,48⟩,⟨0,8,24⟩,⟨0,16,32⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord43 : clear ⟨1,3,2,7⟩ [⟨2,14,24⟩,⟨0,4,12⟩,⟨0,8,16⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord41,chord42⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord44 : clear ⟨2,7,3,11⟩ [⟨4,30,56⟩,⟨4,28,48⟩,⟨0,8,24⟩,⟨0,16,32⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord45 : clear ⟨3,11,1,4⟩ [⟨4,30,56⟩,⟨4,28,48⟩,⟨0,8,24⟩,⟨0,16,32⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord46 : clear ⟨2,7,1,4⟩ [⟨2,14,24⟩,⟨0,4,12⟩,⟨0,8,16⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord44,chord45⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord47 : clear ⟨1,3,1,4⟩ [⟨0,2,6⟩,⟨0,4,8⟩] 32=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord43,chord46⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord48 : clear ⟨1,4,2,9⟩ [⟨2,18,40⟩,⟨0,4,16⟩,⟨0,8,24⟩,⟨0,16,32⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord49 : clear ⟨2,9,1,5⟩ [⟨2,18,40⟩,⟨0,4,16⟩,⟨0,8,24⟩,⟨0,16,32⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord50 : clear ⟨1,4,1,5⟩ [⟨0,2,8⟩,⟨0,4,12⟩,⟨0,8,16⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord48,chord49⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord51 : clear ⟨1,5,0,1⟩ [⟨0,2,8⟩,⟨0,4,12⟩,⟨0,8,16⟩] 31=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord52 : clear ⟨1,4,0,1⟩ [⟨0,2,6⟩,⟨0,4,8⟩] 32=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord50,chord51⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord53 : clear ⟨1,3,0,1⟩ [⟨0,2,4⟩] 33=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord47,chord52⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord54 : clear ⟨1,2,0,1⟩ [] 34=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord34,chord53⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord55 : clear ⟨2,1,9,5⟩ [⟨28,30,8⟩,⟨40,44,12⟩,⟨48,56,16⟩,⟨32,48,16⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord56 : clear ⟨9,5,16,9⟩ [⟨126,142,40⟩,⟨56,60,16⟩,⟨80,88,24⟩,⟨96,112,32⟩,⟨64,96,32⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord57 : clear ⟨16,9,23,13⟩ [⟨224,254,72⟩,⟨252,284,80⟩,⟨112,120,32⟩,⟨160,176,48⟩,⟨192,224,64⟩,⟨128,192,64⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord58 : clear ⟨23,13,30,17⟩ [⟨322,366,104⟩,⟨448,508,144⟩,⟨504,568,160⟩,⟨224,240,64⟩,⟨320,352,96⟩,⟨384,448,128⟩,⟨256,384,128⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord59 : clear ⟨30,17,7,4⟩ [⟨322,366,104⟩,⟨448,508,144⟩,⟨504,568,160⟩,⟨224,240,64⟩,⟨320,352,96⟩,⟨384,448,128⟩,⟨256,384,128⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord60 : clear ⟨23,13,7,4⟩ [⟨224,254,72⟩,⟨252,284,80⟩,⟨112,120,32⟩,⟨160,176,48⟩,⟨192,224,64⟩,⟨128,192,64⟩] 28=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord58,chord59⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord61 : clear ⟨16,9,7,4⟩ [⟨126,142,40⟩,⟨56,60,16⟩,⟨80,88,24⟩,⟨96,112,32⟩,⟨64,96,32⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord57,chord60⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord62 : clear ⟨9,5,7,4⟩ [⟨28,30,8⟩,⟨40,44,12⟩,⟨48,56,16⟩,⟨32,48,16⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord56,chord61⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord63 : clear ⟨2,1,7,4⟩ [⟨20,22,6⟩,⟨24,28,8⟩,⟨16,24,8⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord55,chord62⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord64 : clear ⟨7,4,33,19⟩ [⟨364,418,120⟩,⟨532,612,176⟩,⟨672,776,224⟩,⟨560,656,192⟩,⟨320,352,96⟩,⟨384,448,128⟩,⟨256,384,128⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord65 : clear ⟨33,19,26,15⟩ [⟨364,418,120⟩,⟨532,612,176⟩,⟨672,776,224⟩,⟨560,656,192⟩,⟨320,352,96⟩,⟨384,448,128⟩,⟨256,384,128⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord66 : clear ⟨7,4,26,15⟩ [⟨266,306,88⟩,⟨336,388,112⟩,⟨280,328,96⟩,⟨160,176,48⟩,⟨192,224,64⟩,⟨128,192,64⟩] 28=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord64,chord65⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord67 : clear ⟨26,15,19,11⟩ [⟨266,306,88⟩,⟨336,388,112⟩,⟨280,328,96⟩,⟨160,176,48⟩,⟨192,224,64⟩,⟨128,192,64⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord68 : clear ⟨7,4,19,11⟩ [⟨168,194,56⟩,⟨140,164,48⟩,⟨80,88,24⟩,⟨96,112,32⟩,⟨64,96,32⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord66,chord67⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord69 : clear ⟨19,11,12,7⟩ [⟨168,194,56⟩,⟨140,164,48⟩,⟨80,88,24⟩,⟨96,112,32⟩,⟨64,96,32⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord70 : clear ⟨7,4,12,7⟩ [⟨70,82,24⟩,⟨40,44,12⟩,⟨48,56,16⟩,⟨32,48,16⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord68,chord69⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord71 : clear ⟨12,7,29,17⟩ [⟨408,478,140⟩,⟨240,284,84⟩,⟨280,328,96⟩,⟨160,176,48⟩,⟨192,224,64⟩,⟨128,192,64⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord72 : clear ⟨29,17,17,10⟩ [⟨408,478,140⟩,⟨240,284,84⟩,⟨280,328,96⟩,⟨160,176,48⟩,⟨192,224,64⟩,⟨128,192,64⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord73 : clear ⟨12,7,17,10⟩ [⟨120,142,42⟩,⟨140,164,48⟩,⟨80,88,24⟩,⟨96,112,32⟩,⟨64,96,32⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord71,chord72⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord74 : clear ⟨17,10,56,33⟩ [⟨1326,1562,460⟩,⟨1496,1764,520⟩,⟨680,808,240⟩,⟨960,1136,336⟩,⟨1120,1312,384⟩,⟨640,704,192⟩,⟨768,896,256⟩,⟨512,768,256⟩] 26=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord75 : clear ⟨56,33,39,23⟩ [⟨1326,1562,460⟩,⟨1496,1764,520⟩,⟨680,808,240⟩,⟨960,1136,336⟩,⟨1120,1312,384⟩,⟨640,704,192⟩,⟨768,896,256⟩,⟨512,768,256⟩] 26=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord76 : clear ⟨17,10,39,23⟩ [⟨748,882,260⟩,⟨340,404,120⟩,⟨480,568,168⟩,⟨560,656,192⟩,⟨320,352,96⟩,⟨384,448,128⟩,⟨256,384,128⟩] 27=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord74,chord75⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord77 : clear ⟨39,23,22,13⟩ [⟨748,882,260⟩,⟨340,404,120⟩,⟨480,568,168⟩,⟨560,656,192⟩,⟨320,352,96⟩,⟨384,448,128⟩,⟨256,384,128⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord78 : clear ⟨17,10,22,13⟩ [⟨170,202,60⟩,⟨240,284,84⟩,⟨280,328,96⟩,⟨160,176,48⟩,⟨192,224,64⟩,⟨128,192,64⟩] 28=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord76,chord77⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord79 : clear ⟨22,13,5,3⟩ [⟨170,202,60⟩,⟨240,284,84⟩,⟨280,328,96⟩,⟨160,176,48⟩,⟨192,224,64⟩,⟨128,192,64⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord80 : clear ⟨17,10,5,3⟩ [⟨120,142,42⟩,⟨140,164,48⟩,⟨80,88,24⟩,⟨96,112,32⟩,⟨64,96,32⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord78,chord79⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord81 : clear ⟨12,7,5,3⟩ [⟨70,82,24⟩,⟨40,44,12⟩,⟨48,56,16⟩,⟨32,48,16⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord73,chord80⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord82 : clear ⟨7,4,5,3⟩ [⟨20,22,6⟩,⟨24,28,8⟩,⟨16,24,8⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord70,chord81⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord83 : clear ⟨2,1,5,3⟩ [⟨12,14,4⟩,⟨8,12,4⟩] 32=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord63,chord82⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord84 : clear ⟨5,3,23,14⟩ [⟨180,218,66⟩,⟨260,316,96⟩,⟨320,392,120⟩,⟨240,304,96⟩,⟨192,224,64⟩,⟨128,192,64⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord85 : clear ⟨23,14,41,25⟩ [⟨828,1010,308⟩,⟨360,436,132⟩,⟨520,632,192⟩,⟨640,784,240⟩,⟨480,608,192⟩,⟨384,448,128⟩,⟨256,384,128⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord86 : clear ⟨41,25,18,11⟩ [⟨828,1010,308⟩,⟨360,436,132⟩,⟨520,632,192⟩,⟨640,784,240⟩,⟨480,608,192⟩,⟨384,448,128⟩,⟨256,384,128⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord87 : clear ⟨23,14,18,11⟩ [⟨180,218,66⟩,⟨260,316,96⟩,⟨320,392,120⟩,⟨240,304,96⟩,⟨192,224,64⟩,⟨128,192,64⟩] 28=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord85,chord86⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord88 : clear ⟨5,3,18,11⟩ [⟨130,158,48⟩,⟨160,196,60⟩,⟨120,152,48⟩,⟨96,112,32⟩,⟨64,96,32⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord84,chord87⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord89 : clear ⟨18,11,13,8⟩ [⟨130,158,48⟩,⟨160,196,60⟩,⟨120,152,48⟩,⟨96,112,32⟩,⟨64,96,32⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord90 : clear ⟨5,3,13,8⟩ [⟨80,98,30⟩,⟨60,76,24⟩,⟨48,56,16⟩,⟨32,48,16⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord88,chord89⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord91 : clear ⟨13,8,8,5⟩ [⟨80,98,30⟩,⟨60,76,24⟩,⟨48,56,16⟩,⟨32,48,16⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord92 : clear ⟨5,3,8,5⟩ [⟨30,38,12⟩,⟨24,28,8⟩,⟨16,24,8⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord90,chord91⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord93 : clear ⟨8,5,35,22⟩ [⟨432,542,170⟩,⟨608,764,240⟩,⟨704,888,280⟩,⟨384,496,160⟩,⟨480,608,192⟩,⟨384,448,128⟩,⟨256,384,128⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord94 : clear ⟨35,22,27,17⟩ [⟨432,542,170⟩,⟨608,764,240⟩,⟨704,888,280⟩,⟨384,496,160⟩,⟨480,608,192⟩,⟨384,448,128⟩,⟨256,384,128⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord95 : clear ⟨8,5,27,17⟩ [⟨304,382,120⟩,⟨352,444,140⟩,⟨192,248,80⟩,⟨240,304,96⟩,⟨192,224,64⟩,⟨128,192,64⟩] 28=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord93,chord94⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord96 : clear ⟨27,17,19,12⟩ [⟨304,382,120⟩,⟨352,444,140⟩,⟨192,248,80⟩,⟨240,304,96⟩,⟨192,224,64⟩,⟨128,192,64⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord97 : clear ⟨8,5,19,12⟩ [⟨176,222,70⟩,⟨96,124,40⟩,⟨120,152,48⟩,⟨96,112,32⟩,⟨64,96,32⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord95,chord96⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord98 : clear ⟨19,12,11,7⟩ [⟨176,222,70⟩,⟨96,124,40⟩,⟨120,152,48⟩,⟨96,112,32⟩,⟨64,96,32⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord99 : clear ⟨8,5,11,7⟩ [⟨48,62,20⟩,⟨60,76,24⟩,⟨48,56,16⟩,⟨32,48,16⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord97,chord98⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord100 : clear ⟨11,7,36,23⟩ [⟨550,702,224⟩,⟨616,788,252⟩,⟨264,344,112⟩,⟨384,496,160⟩,⟨480,608,192⟩,⟨384,448,128⟩,⟨256,384,128⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord101 : clear ⟨36,23,25,16⟩ [⟨550,702,224⟩,⟨616,788,252⟩,⟨264,344,112⟩,⟨384,496,160⟩,⟨480,608,192⟩,⟨384,448,128⟩,⟨256,384,128⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord102 : clear ⟨11,7,25,16⟩ [⟨308,394,126⟩,⟨132,172,56⟩,⟨192,248,80⟩,⟨240,304,96⟩,⟨192,224,64⟩,⟨128,192,64⟩] 28=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord100,chord101⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord103 : clear ⟨25,16,14,9⟩ [⟨308,394,126⟩,⟨132,172,56⟩,⟨192,248,80⟩,⟨240,304,96⟩,⟨192,224,64⟩,⟨128,192,64⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord104 : clear ⟨11,7,14,9⟩ [⟨66,86,28⟩,⟨96,124,40⟩,⟨120,152,48⟩,⟨96,112,32⟩,⟨64,96,32⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord102,chord103⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord105 : clear ⟨14,9,3,2⟩ [⟨66,86,28⟩,⟨96,124,40⟩,⟨120,152,48⟩,⟨96,112,32⟩,⟨64,96,32⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord106 : clear ⟨11,7,3,2⟩ [⟨48,62,20⟩,⟨60,76,24⟩,⟨48,56,16⟩,⟨32,48,16⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord104,chord105⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord107 : clear ⟨8,5,3,2⟩ [⟨30,38,12⟩,⟨24,28,8⟩,⟨16,24,8⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord99,chord106⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord108 : clear ⟨5,3,3,2⟩ [⟨12,14,4⟩,⟨8,12,4⟩] 32=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord92,chord107⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord109 : clear ⟨2,1,3,2⟩ [⟨4,6,2⟩] 33=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord83,chord108⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord110 : clear ⟨3,2,13,9⟩ [⟨60,82,28⟩,⟨84,116,40⟩,⟨96,136,48⟩,⟨48,80,32⟩,⟨64,96,32⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord111 : clear ⟨13,9,23,16⟩ [⟨260,362,126⟩,⟨120,164,56⟩,⟨168,232,80⟩,⟨192,272,96⟩,⟨96,160,64⟩,⟨128,192,64⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord112 : clear ⟨23,16,33,23⟩ [⟨460,642,224⟩,⟨520,724,252⟩,⟨240,328,112⟩,⟨336,464,160⟩,⟨384,544,192⟩,⟨192,320,128⟩,⟨256,384,128⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord113 : clear ⟨33,23,43,30⟩ [⟨660,922,322⟩,⟨920,1284,448⟩,⟨1040,1448,504⟩,⟨480,656,224⟩,⟨672,928,320⟩,⟨768,1088,384⟩,⟨384,640,256⟩,⟨512,768,256⟩] 26=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord114 : clear ⟨43,30,10,7⟩ [⟨660,922,322⟩,⟨920,1284,448⟩,⟨1040,1448,504⟩,⟨480,656,224⟩,⟨672,928,320⟩,⟨768,1088,384⟩,⟨384,640,256⟩,⟨512,768,256⟩] 26=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord115 : clear ⟨33,23,10,7⟩ [⟨460,642,224⟩,⟨520,724,252⟩,⟨240,328,112⟩,⟨336,464,160⟩,⟨384,544,192⟩,⟨192,320,128⟩,⟨256,384,128⟩] 27=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord113,chord114⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord116 : clear ⟨23,16,10,7⟩ [⟨260,362,126⟩,⟨120,164,56⟩,⟨168,232,80⟩,⟨192,272,96⟩,⟨96,160,64⟩,⟨128,192,64⟩] 28=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord112,chord115⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord117 : clear ⟨13,9,10,7⟩ [⟨60,82,28⟩,⟨84,116,40⟩,⟨96,136,48⟩,⟨48,80,32⟩,⟨64,96,32⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord111,chord116⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord118 : clear ⟨3,2,10,7⟩ [⟨42,58,20⟩,⟨48,68,24⟩,⟨24,40,16⟩,⟨32,48,16⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord110,chord117⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord119 : clear ⟨10,7,17,12⟩ [⟨140,198,70⟩,⟨84,116,40⟩,⟨96,136,48⟩,⟨48,80,32⟩,⟨64,96,32⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord120 : clear ⟨17,12,24,17⟩ [⟨238,338,120⟩,⟨280,396,140⟩,⟨168,232,80⟩,⟨192,272,96⟩,⟨96,160,64⟩,⟨128,192,64⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord121 : clear ⟨24,17,31,22⟩ [⟨336,478,170⟩,⟨476,676,240⟩,⟨560,792,280⟩,⟨336,464,160⟩,⟨384,544,192⟩,⟨192,320,128⟩,⟨256,384,128⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord122 : clear ⟨31,22,7,5⟩ [⟨336,478,170⟩,⟨476,676,240⟩,⟨560,792,280⟩,⟨336,464,160⟩,⟨384,544,192⟩,⟨192,320,128⟩,⟨256,384,128⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord123 : clear ⟨24,17,7,5⟩ [⟨238,338,120⟩,⟨280,396,140⟩,⟨168,232,80⟩,⟨192,272,96⟩,⟨96,160,64⟩,⟨128,192,64⟩] 28=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord121,chord122⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord124 : clear ⟨17,12,7,5⟩ [⟨140,198,70⟩,⟨84,116,40⟩,⟨96,136,48⟩,⟨48,80,32⟩,⟨64,96,32⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord120,chord123⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord125 : clear ⟨10,7,7,5⟩ [⟨42,58,20⟩,⟨48,68,24⟩,⟨24,40,16⟩,⟨32,48,16⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord119,chord124⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord126 : clear ⟨3,2,7,5⟩ [⟨24,34,12⟩,⟨12,20,8⟩,⟨16,24,8⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord118,chord125⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord127 : clear ⟨7,5,11,8⟩ [⟨56,82,30⟩,⟨48,68,24⟩,⟨24,40,16⟩,⟨32,48,16⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord128 : clear ⟨11,8,15,11⟩ [⟨88,130,48⟩,⟨112,164,60⟩,⟨96,136,48⟩,⟨48,80,32⟩,⟨64,96,32⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord129 : clear ⟨15,11,34,25⟩ [⟨570,838,308⟩,⟨240,356,132⟩,⟨352,520,192⟩,⟨448,656,240⟩,⟨384,544,192⟩,⟨192,320,128⟩,⟨256,384,128⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord130 : clear ⟨34,25,19,14⟩ [⟨570,838,308⟩,⟨240,356,132⟩,⟨352,520,192⟩,⟨448,656,240⟩,⟨384,544,192⟩,⟨192,320,128⟩,⟨256,384,128⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord131 : clear ⟨15,11,19,14⟩ [⟨120,178,66⟩,⟨176,260,96⟩,⟨224,328,120⟩,⟨192,272,96⟩,⟨96,160,64⟩,⟨128,192,64⟩] 28=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord129,chord130⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord132 : clear ⟨19,14,4,3⟩ [⟨120,178,66⟩,⟨176,260,96⟩,⟨224,328,120⟩,⟨192,272,96⟩,⟨96,160,64⟩,⟨128,192,64⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord133 : clear ⟨15,11,4,3⟩ [⟨88,130,48⟩,⟨112,164,60⟩,⟨96,136,48⟩,⟨48,80,32⟩,⟨64,96,32⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord131,chord132⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord134 : clear ⟨11,8,4,3⟩ [⟨56,82,30⟩,⟨48,68,24⟩,⟨24,40,16⟩,⟨32,48,16⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord128,chord133⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord135 : clear ⟨7,5,4,3⟩ [⟨24,34,12⟩,⟨12,20,8⟩,⟨16,24,8⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord127,chord134⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord136 : clear ⟨3,2,4,3⟩ [⟨6,10,4⟩,⟨8,12,4⟩] 32=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord126,chord135⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord137 : clear ⟨4,3,17,13⟩ [⟨104,158,60⟩,⟨144,220,84⟩,⟨160,248,96⟩,⟨64,112,48⟩,⟨96,160,64⟩,⟨128,192,64⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord138 : clear ⟨17,13,13,10⟩ [⟨104,158,60⟩,⟨144,220,84⟩,⟨160,248,96⟩,⟨64,112,48⟩,⟨96,160,64⟩,⟨128,192,64⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord139 : clear ⟨4,3,13,10⟩ [⟨72,110,42⟩,⟨80,124,48⟩,⟨32,56,24⟩,⟨48,80,32⟩,⟨64,96,32⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord137,chord138⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord140 : clear ⟨13,10,9,7⟩ [⟨72,110,42⟩,⟨80,124,48⟩,⟨32,56,24⟩,⟨48,80,32⟩,⟨64,96,32⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord141 : clear ⟨4,3,9,7⟩ [⟨40,62,24⟩,⟨16,28,12⟩,⟨24,40,16⟩,⟨32,48,16⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord139,chord140⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord142 : clear ⟨9,7,14,11⟩ [⟨90,142,56⟩,⟨80,124,48⟩,⟨32,56,24⟩,⟨48,80,32⟩,⟨64,96,32⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord143 : clear ⟨14,11,5,4⟩ [⟨90,142,56⟩,⟨80,124,48⟩,⟨32,56,24⟩,⟨48,80,32⟩,⟨64,96,32⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord144 : clear ⟨9,7,5,4⟩ [⟨40,62,24⟩,⟨16,28,12⟩,⟨24,40,16⟩,⟨32,48,16⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord142,chord143⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord145 : clear ⟨4,3,5,4⟩ [⟨8,14,6⟩,⟨12,20,8⟩,⟨16,24,8⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord141,chord144⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord146 : clear ⟨5,4,11,9⟩ [⟨60,98,40⟩,⟨20,36,16⟩,⟨32,56,24⟩,⟨48,80,32⟩,⟨64,96,32⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord147 : clear ⟨11,9,6,5⟩ [⟨60,98,40⟩,⟨20,36,16⟩,⟨32,56,24⟩,⟨48,80,32⟩,⟨64,96,32⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord148 : clear ⟨5,4,6,5⟩ [⟨10,18,8⟩,⟨16,28,12⟩,⟨24,40,16⟩,⟨32,48,16⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord146,chord147⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord149 : clear ⟨6,5,1,1⟩ [⟨10,18,8⟩,⟨16,28,12⟩,⟨24,40,16⟩,⟨32,48,16⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord150 : clear ⟨5,4,1,1⟩ [⟨8,14,6⟩,⟨12,20,8⟩,⟨16,24,8⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord148,chord149⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord151 : clear ⟨4,3,1,1⟩ [⟨6,10,4⟩,⟨8,12,4⟩] 32=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord145,chord150⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord152 : clear ⟨3,2,1,1⟩ [⟨4,6,2⟩] 33=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord136,chord151⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord153 : clear ⟨2,1,1,1⟩ [] 34=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord109,chord152⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord154 : clear ⟨1,1,5,6⟩ [⟨8,18,10⟩,⟨12,28,16⟩,⟨16,40,24⟩,⟨16,48,32⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord155 : clear ⟨5,6,9,11⟩ [⟨40,98,60⟩,⟨16,36,20⟩,⟨24,56,32⟩,⟨32,80,48⟩,⟨32,96,64⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord156 : clear ⟨9,11,4,5⟩ [⟨40,98,60⟩,⟨16,36,20⟩,⟨24,56,32⟩,⟨32,80,48⟩,⟨32,96,64⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord157 : clear ⟨5,6,4,5⟩ [⟨8,18,10⟩,⟨12,28,16⟩,⟨16,40,24⟩,⟨16,48,32⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord155,chord156⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord158 : clear ⟨1,1,4,5⟩ [⟨6,14,8⟩,⟨8,20,12⟩,⟨8,24,16⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord154,chord157⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord159 : clear ⟨4,5,11,14⟩ [⟨56,142,90⟩,⟨48,124,80⟩,⟨24,56,32⟩,⟨32,80,48⟩,⟨32,96,64⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord160 : clear ⟨11,14,7,9⟩ [⟨56,142,90⟩,⟨48,124,80⟩,⟨24,56,32⟩,⟨32,80,48⟩,⟨32,96,64⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord161 : clear ⟨4,5,7,9⟩ [⟨24,62,40⟩,⟨12,28,16⟩,⟨16,40,24⟩,⟨16,48,32⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord159,chord160⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord162 : clear ⟨7,9,10,13⟩ [⟨42,110,72⟩,⟨48,124,80⟩,⟨24,56,32⟩,⟨32,80,48⟩,⟨32,96,64⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord163 : clear ⟨10,13,13,17⟩ [⟨60,158,104⟩,⟨84,220,144⟩,⟨96,248,160⟩,⟨48,112,64⟩,⟨64,160,96⟩,⟨64,192,128⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord164 : clear ⟨13,17,3,4⟩ [⟨60,158,104⟩,⟨84,220,144⟩,⟨96,248,160⟩,⟨48,112,64⟩,⟨64,160,96⟩,⟨64,192,128⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord165 : clear ⟨10,13,3,4⟩ [⟨42,110,72⟩,⟨48,124,80⟩,⟨24,56,32⟩,⟨32,80,48⟩,⟨32,96,64⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord163,chord164⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord166 : clear ⟨7,9,3,4⟩ [⟨24,62,40⟩,⟨12,28,16⟩,⟨16,40,24⟩,⟨16,48,32⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord162,chord165⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord167 : clear ⟨4,5,3,4⟩ [⟨6,14,8⟩,⟨8,20,12⟩,⟨8,24,16⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord161,chord166⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord168 : clear ⟨1,1,3,4⟩ [⟨4,10,6⟩,⟨4,12,8⟩] 32=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord158,chord167⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord169 : clear ⟨3,4,14,19⟩ [⟨66,178,120⟩,⟨96,260,176⟩,⟨120,328,224⟩,⟨96,272,192⟩,⟨64,160,96⟩,⟨64,192,128⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord170 : clear ⟨14,19,25,34⟩ [⟨308,838,570⟩,⟨132,356,240⟩,⟨192,520,352⟩,⟨240,656,448⟩,⟨192,544,384⟩,⟨128,320,192⟩,⟨128,384,256⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord171 : clear ⟨25,34,11,15⟩ [⟨308,838,570⟩,⟨132,356,240⟩,⟨192,520,352⟩,⟨240,656,448⟩,⟨192,544,384⟩,⟨128,320,192⟩,⟨128,384,256⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord172 : clear ⟨14,19,11,15⟩ [⟨66,178,120⟩,⟨96,260,176⟩,⟨120,328,224⟩,⟨96,272,192⟩,⟨64,160,96⟩,⟨64,192,128⟩] 28=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord170,chord171⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord173 : clear ⟨3,4,11,15⟩ [⟨48,130,88⟩,⟨60,164,112⟩,⟨48,136,96⟩,⟨32,80,48⟩,⟨32,96,64⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord169,chord172⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord174 : clear ⟨11,15,8,11⟩ [⟨48,130,88⟩,⟨60,164,112⟩,⟨48,136,96⟩,⟨32,80,48⟩,⟨32,96,64⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord175 : clear ⟨3,4,8,11⟩ [⟨30,82,56⟩,⟨24,68,48⟩,⟨16,40,24⟩,⟨16,48,32⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord173,chord174⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord176 : clear ⟨8,11,5,7⟩ [⟨30,82,56⟩,⟨24,68,48⟩,⟨16,40,24⟩,⟨16,48,32⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord177 : clear ⟨3,4,5,7⟩ [⟨12,34,24⟩,⟨8,20,12⟩,⟨8,24,16⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord175,chord176⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord178 : clear ⟨5,7,22,31⟩ [⟨170,478,336⟩,⟨240,676,476⟩,⟨280,792,560⟩,⟨160,464,336⟩,⟨192,544,384⟩,⟨128,320,192⟩,⟨128,384,256⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord179 : clear ⟨22,31,17,24⟩ [⟨170,478,336⟩,⟨240,676,476⟩,⟨280,792,560⟩,⟨160,464,336⟩,⟨192,544,384⟩,⟨128,320,192⟩,⟨128,384,256⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord180 : clear ⟨5,7,17,24⟩ [⟨120,338,238⟩,⟨140,396,280⟩,⟨80,232,168⟩,⟨96,272,192⟩,⟨64,160,96⟩,⟨64,192,128⟩] 28=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord178,chord179⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord181 : clear ⟨17,24,12,17⟩ [⟨120,338,238⟩,⟨140,396,280⟩,⟨80,232,168⟩,⟨96,272,192⟩,⟨64,160,96⟩,⟨64,192,128⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord182 : clear ⟨5,7,12,17⟩ [⟨70,198,140⟩,⟨40,116,84⟩,⟨48,136,96⟩,⟨32,80,48⟩,⟨32,96,64⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord180,chord181⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord183 : clear ⟨12,17,7,10⟩ [⟨70,198,140⟩,⟨40,116,84⟩,⟨48,136,96⟩,⟨32,80,48⟩,⟨32,96,64⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord184 : clear ⟨5,7,7,10⟩ [⟨20,58,42⟩,⟨24,68,48⟩,⟨16,40,24⟩,⟨16,48,32⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord182,chord183⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord185 : clear ⟨7,10,30,43⟩ [⟨322,922,660⟩,⟨448,1284,920⟩,⟨504,1448,1040⟩,⟨224,656,480⟩,⟨320,928,672⟩,⟨384,1088,768⟩,⟨256,640,384⟩,⟨256,768,512⟩] 26=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord186 : clear ⟨30,43,23,33⟩ [⟨322,922,660⟩,⟨448,1284,920⟩,⟨504,1448,1040⟩,⟨224,656,480⟩,⟨320,928,672⟩,⟨384,1088,768⟩,⟨256,640,384⟩,⟨256,768,512⟩] 26=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord187 : clear ⟨7,10,23,33⟩ [⟨224,642,460⟩,⟨252,724,520⟩,⟨112,328,240⟩,⟨160,464,336⟩,⟨192,544,384⟩,⟨128,320,192⟩,⟨128,384,256⟩] 27=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord185,chord186⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord188 : clear ⟨23,33,16,23⟩ [⟨224,642,460⟩,⟨252,724,520⟩,⟨112,328,240⟩,⟨160,464,336⟩,⟨192,544,384⟩,⟨128,320,192⟩,⟨128,384,256⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord189 : clear ⟨7,10,16,23⟩ [⟨126,362,260⟩,⟨56,164,120⟩,⟨80,232,168⟩,⟨96,272,192⟩,⟨64,160,96⟩,⟨64,192,128⟩] 28=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord187,chord188⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord190 : clear ⟨16,23,9,13⟩ [⟨126,362,260⟩,⟨56,164,120⟩,⟨80,232,168⟩,⟨96,272,192⟩,⟨64,160,96⟩,⟨64,192,128⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord191 : clear ⟨7,10,9,13⟩ [⟨28,82,60⟩,⟨40,116,84⟩,⟨48,136,96⟩,⟨32,80,48⟩,⟨32,96,64⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord189,chord190⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord192 : clear ⟨9,13,2,3⟩ [⟨28,82,60⟩,⟨40,116,84⟩,⟨48,136,96⟩,⟨32,80,48⟩,⟨32,96,64⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord193 : clear ⟨7,10,2,3⟩ [⟨20,58,42⟩,⟨24,68,48⟩,⟨16,40,24⟩,⟨16,48,32⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord191,chord192⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord194 : clear ⟨5,7,2,3⟩ [⟨12,34,24⟩,⟨8,20,12⟩,⟨8,24,16⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord184,chord193⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord195 : clear ⟨3,4,2,3⟩ [⟨4,10,6⟩,⟨4,12,8⟩] 32=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord177,chord194⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord196 : clear ⟨1,1,2,3⟩ [⟨2,6,4⟩] 33=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord168,chord195⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord197 : clear ⟨2,3,9,14⟩ [⟨28,86,66⟩,⟨40,124,96⟩,⟨48,152,120⟩,⟨32,112,96⟩,⟨32,96,64⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord198 : clear ⟨9,14,16,25⟩ [⟨126,394,308⟩,⟨56,172,132⟩,⟨80,248,192⟩,⟨96,304,240⟩,⟨64,224,192⟩,⟨64,192,128⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord199 : clear ⟨16,25,23,36⟩ [⟨224,702,550⟩,⟨252,788,616⟩,⟨112,344,264⟩,⟨160,496,384⟩,⟨192,608,480⟩,⟨128,448,384⟩,⟨128,384,256⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord200 : clear ⟨23,36,7,11⟩ [⟨224,702,550⟩,⟨252,788,616⟩,⟨112,344,264⟩,⟨160,496,384⟩,⟨192,608,480⟩,⟨128,448,384⟩,⟨128,384,256⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord201 : clear ⟨16,25,7,11⟩ [⟨126,394,308⟩,⟨56,172,132⟩,⟨80,248,192⟩,⟨96,304,240⟩,⟨64,224,192⟩,⟨64,192,128⟩] 28=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord199,chord200⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord202 : clear ⟨9,14,7,11⟩ [⟨28,86,66⟩,⟨40,124,96⟩,⟨48,152,120⟩,⟨32,112,96⟩,⟨32,96,64⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord198,chord201⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord203 : clear ⟨2,3,7,11⟩ [⟨20,62,48⟩,⟨24,76,60⟩,⟨16,56,48⟩,⟨16,48,32⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord197,chord202⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord204 : clear ⟨7,11,12,19⟩ [⟨70,222,176⟩,⟨40,124,96⟩,⟨48,152,120⟩,⟨32,112,96⟩,⟨32,96,64⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord205 : clear ⟨12,19,17,27⟩ [⟨120,382,304⟩,⟨140,444,352⟩,⟨80,248,192⟩,⟨96,304,240⟩,⟨64,224,192⟩,⟨64,192,128⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord206 : clear ⟨17,27,22,35⟩ [⟨170,542,432⟩,⟨240,764,608⟩,⟨280,888,704⟩,⟨160,496,384⟩,⟨192,608,480⟩,⟨128,448,384⟩,⟨128,384,256⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord207 : clear ⟨22,35,5,8⟩ [⟨170,542,432⟩,⟨240,764,608⟩,⟨280,888,704⟩,⟨160,496,384⟩,⟨192,608,480⟩,⟨128,448,384⟩,⟨128,384,256⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord208 : clear ⟨17,27,5,8⟩ [⟨120,382,304⟩,⟨140,444,352⟩,⟨80,248,192⟩,⟨96,304,240⟩,⟨64,224,192⟩,⟨64,192,128⟩] 28=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord206,chord207⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord209 : clear ⟨12,19,5,8⟩ [⟨70,222,176⟩,⟨40,124,96⟩,⟨48,152,120⟩,⟨32,112,96⟩,⟨32,96,64⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord205,chord208⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord210 : clear ⟨7,11,5,8⟩ [⟨20,62,48⟩,⟨24,76,60⟩,⟨16,56,48⟩,⟨16,48,32⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord204,chord209⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord211 : clear ⟨2,3,5,8⟩ [⟨12,38,30⟩,⟨8,28,24⟩,⟨8,24,16⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord203,chord210⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord212 : clear ⟨5,8,8,13⟩ [⟨30,98,80⟩,⟨24,76,60⟩,⟨16,56,48⟩,⟨16,48,32⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord213 : clear ⟨8,13,11,18⟩ [⟨48,158,130⟩,⟨60,196,160⟩,⟨48,152,120⟩,⟨32,112,96⟩,⟨32,96,64⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord214 : clear ⟨11,18,25,41⟩ [⟨308,1010,828⟩,⟨132,436,360⟩,⟨192,632,520⟩,⟨240,784,640⟩,⟨192,608,480⟩,⟨128,448,384⟩,⟨128,384,256⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord215 : clear ⟨25,41,14,23⟩ [⟨308,1010,828⟩,⟨132,436,360⟩,⟨192,632,520⟩,⟨240,784,640⟩,⟨192,608,480⟩,⟨128,448,384⟩,⟨128,384,256⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord216 : clear ⟨11,18,14,23⟩ [⟨66,218,180⟩,⟨96,316,260⟩,⟨120,392,320⟩,⟨96,304,240⟩,⟨64,224,192⟩,⟨64,192,128⟩] 28=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord214,chord215⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord217 : clear ⟨14,23,3,5⟩ [⟨66,218,180⟩,⟨96,316,260⟩,⟨120,392,320⟩,⟨96,304,240⟩,⟨64,224,192⟩,⟨64,192,128⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord218 : clear ⟨11,18,3,5⟩ [⟨48,158,130⟩,⟨60,196,160⟩,⟨48,152,120⟩,⟨32,112,96⟩,⟨32,96,64⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord216,chord217⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord219 : clear ⟨8,13,3,5⟩ [⟨30,98,80⟩,⟨24,76,60⟩,⟨16,56,48⟩,⟨16,48,32⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord213,chord218⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord220 : clear ⟨5,8,3,5⟩ [⟨12,38,30⟩,⟨8,28,24⟩,⟨8,24,16⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord212,chord219⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord221 : clear ⟨2,3,3,5⟩ [⟨4,14,12⟩,⟨4,12,8⟩] 32=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord211,chord220⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord222 : clear ⟨3,5,13,22⟩ [⟨60,202,170⟩,⟨84,284,240⟩,⟨96,328,280⟩,⟨48,176,160⟩,⟨64,224,192⟩,⟨64,192,128⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord223 : clear ⟨13,22,23,39⟩ [⟨260,882,748⟩,⟨120,404,340⟩,⟨168,568,480⟩,⟨192,656,560⟩,⟨96,352,320⟩,⟨128,448,384⟩,⟨128,384,256⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord224 : clear ⟨23,39,33,56⟩ [⟨460,1562,1326⟩,⟨520,1764,1496⟩,⟨240,808,680⟩,⟨336,1136,960⟩,⟨384,1312,1120⟩,⟨192,704,640⟩,⟨256,896,768⟩,⟨256,768,512⟩] 26=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord225 : clear ⟨33,56,10,17⟩ [⟨460,1562,1326⟩,⟨520,1764,1496⟩,⟨240,808,680⟩,⟨336,1136,960⟩,⟨384,1312,1120⟩,⟨192,704,640⟩,⟨256,896,768⟩,⟨256,768,512⟩] 26=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord226 : clear ⟨23,39,10,17⟩ [⟨260,882,748⟩,⟨120,404,340⟩,⟨168,568,480⟩,⟨192,656,560⟩,⟨96,352,320⟩,⟨128,448,384⟩,⟨128,384,256⟩] 27=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord224,chord225⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord227 : clear ⟨13,22,10,17⟩ [⟨60,202,170⟩,⟨84,284,240⟩,⟨96,328,280⟩,⟨48,176,160⟩,⟨64,224,192⟩,⟨64,192,128⟩] 28=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord223,chord226⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord228 : clear ⟨3,5,10,17⟩ [⟨42,142,120⟩,⟨48,164,140⟩,⟨24,88,80⟩,⟨32,112,96⟩,⟨32,96,64⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord222,chord227⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord229 : clear ⟨10,17,17,29⟩ [⟨140,478,408⟩,⟨84,284,240⟩,⟨96,328,280⟩,⟨48,176,160⟩,⟨64,224,192⟩,⟨64,192,128⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord230 : clear ⟨17,29,7,12⟩ [⟨140,478,408⟩,⟨84,284,240⟩,⟨96,328,280⟩,⟨48,176,160⟩,⟨64,224,192⟩,⟨64,192,128⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord231 : clear ⟨10,17,7,12⟩ [⟨42,142,120⟩,⟨48,164,140⟩,⟨24,88,80⟩,⟨32,112,96⟩,⟨32,96,64⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord229,chord230⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord232 : clear ⟨3,5,7,12⟩ [⟨24,82,70⟩,⟨12,44,40⟩,⟨16,56,48⟩,⟨16,48,32⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord228,chord231⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord233 : clear ⟨7,12,11,19⟩ [⟨56,194,168⟩,⟨48,164,140⟩,⟨24,88,80⟩,⟨32,112,96⟩,⟨32,96,64⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord234 : clear ⟨11,19,15,26⟩ [⟨88,306,266⟩,⟨112,388,336⟩,⟨96,328,280⟩,⟨48,176,160⟩,⟨64,224,192⟩,⟨64,192,128⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord235 : clear ⟨15,26,19,33⟩ [⟨120,418,364⟩,⟨176,612,532⟩,⟨224,776,672⟩,⟨192,656,560⟩,⟨96,352,320⟩,⟨128,448,384⟩,⟨128,384,256⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord236 : clear ⟨19,33,4,7⟩ [⟨120,418,364⟩,⟨176,612,532⟩,⟨224,776,672⟩,⟨192,656,560⟩,⟨96,352,320⟩,⟨128,448,384⟩,⟨128,384,256⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord237 : clear ⟨15,26,4,7⟩ [⟨88,306,266⟩,⟨112,388,336⟩,⟨96,328,280⟩,⟨48,176,160⟩,⟨64,224,192⟩,⟨64,192,128⟩] 28=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord235,chord236⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord238 : clear ⟨11,19,4,7⟩ [⟨56,194,168⟩,⟨48,164,140⟩,⟨24,88,80⟩,⟨32,112,96⟩,⟨32,96,64⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord234,chord237⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord239 : clear ⟨7,12,4,7⟩ [⟨24,82,70⟩,⟨12,44,40⟩,⟨16,56,48⟩,⟨16,48,32⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord233,chord238⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord240 : clear ⟨3,5,4,7⟩ [⟨6,22,20⟩,⟨8,28,24⟩,⟨8,24,16⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord232,chord239⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord241 : clear ⟨4,7,17,30⟩ [⟨104,366,322⟩,⟨144,508,448⟩,⟨160,568,504⟩,⟨64,240,224⟩,⟨96,352,320⟩,⟨128,448,384⟩,⟨128,384,256⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord242 : clear ⟨17,30,13,23⟩ [⟨104,366,322⟩,⟨144,508,448⟩,⟨160,568,504⟩,⟨64,240,224⟩,⟨96,352,320⟩,⟨128,448,384⟩,⟨128,384,256⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord243 : clear ⟨4,7,13,23⟩ [⟨72,254,224⟩,⟨80,284,252⟩,⟨32,120,112⟩,⟨48,176,160⟩,⟨64,224,192⟩,⟨64,192,128⟩] 28=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord241,chord242⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord244 : clear ⟨13,23,9,16⟩ [⟨72,254,224⟩,⟨80,284,252⟩,⟨32,120,112⟩,⟨48,176,160⟩,⟨64,224,192⟩,⟨64,192,128⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord245 : clear ⟨4,7,9,16⟩ [⟨40,142,126⟩,⟨16,60,56⟩,⟨24,88,80⟩,⟨32,112,96⟩,⟨32,96,64⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord243,chord244⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord246 : clear ⟨9,16,5,9⟩ [⟨40,142,126⟩,⟨16,60,56⟩,⟨24,88,80⟩,⟨32,112,96⟩,⟨32,96,64⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord247 : clear ⟨4,7,5,9⟩ [⟨8,30,28⟩,⟨12,44,40⟩,⟨16,56,48⟩,⟨16,48,32⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord245,chord246⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord248 : clear ⟨5,9,1,2⟩ [⟨8,30,28⟩,⟨12,44,40⟩,⟨16,56,48⟩,⟨16,48,32⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord249 : clear ⟨4,7,1,2⟩ [⟨6,22,20⟩,⟨8,28,24⟩,⟨8,24,16⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord247,chord248⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord250 : clear ⟨3,5,1,2⟩ [⟨4,14,12⟩,⟨4,12,8⟩] 32=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord240,chord249⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord251 : clear ⟨2,3,1,2⟩ [⟨2,6,4⟩] 33=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord221,chord250⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord252 : clear ⟨1,1,1,2⟩ [] 34=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord196,chord251⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord253 : clear ⟨1,0,5,1⟩ [⟨8,2,0⟩,⟨12,4,0⟩,⟨16,8,0⟩] 31=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord254 : clear ⟨5,1,9,2⟩ [⟨40,18,2⟩,⟨16,4,0⟩,⟨24,8,0⟩,⟨32,16,0⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord255 : clear ⟨9,2,4,1⟩ [⟨40,18,2⟩,⟨16,4,0⟩,⟨24,8,0⟩,⟨32,16,0⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord256 : clear ⟨5,1,4,1⟩ [⟨8,2,0⟩,⟨12,4,0⟩,⟨16,8,0⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord254,chord255⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord257 : clear ⟨1,0,4,1⟩ [⟨6,2,0⟩,⟨8,4,0⟩] 32=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord253,chord256⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord258 : clear ⟨4,1,11,3⟩ [⟨56,30,4⟩,⟨48,28,4⟩,⟨24,8,0⟩,⟨32,16,0⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord259 : clear ⟨11,3,7,2⟩ [⟨56,30,4⟩,⟨48,28,4⟩,⟨24,8,0⟩,⟨32,16,0⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord260 : clear ⟨4,1,7,2⟩ [⟨24,14,2⟩,⟨12,4,0⟩,⟨16,8,0⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord258,chord259⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord261 : clear ⟨7,2,10,3⟩ [⟨42,26,4⟩,⟨48,28,4⟩,⟨24,8,0⟩,⟨32,16,0⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord262 : clear ⟨10,3,13,4⟩ [⟨60,38,6⟩,⟨84,52,8⟩,⟨96,56,8⟩,⟨48,16,0⟩,⟨64,32,0⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord263 : clear ⟨13,4,29,9⟩ [⟨416,258,40⟩,⟨156,100,16⟩,⟨240,152,24⟩,⟨336,208,32⟩,⟨384,224,32⟩,⟨192,64,0⟩,⟨256,128,0⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord264 : clear ⟨29,9,16,5⟩ [⟨416,258,40⟩,⟨156,100,16⟩,⟨240,152,24⟩,⟨336,208,32⟩,⟨384,224,32⟩,⟨192,64,0⟩,⟨256,128,0⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord265 : clear ⟨13,4,16,5⟩ [⟨78,50,8⟩,⟨120,76,12⟩,⟨168,104,16⟩,⟨192,112,16⟩,⟨96,32,0⟩,⟨128,64,0⟩] 28=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord263,chord264⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord266 : clear ⟨16,5,3,1⟩ [⟨78,50,8⟩,⟨120,76,12⟩,⟨168,104,16⟩,⟨192,112,16⟩,⟨96,32,0⟩,⟨128,64,0⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord267 : clear ⟨13,4,3,1⟩ [⟨60,38,6⟩,⟨84,52,8⟩,⟨96,56,8⟩,⟨48,16,0⟩,⟨64,32,0⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord265,chord266⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord268 : clear ⟨10,3,3,1⟩ [⟨42,26,4⟩,⟨48,28,4⟩,⟨24,8,0⟩,⟨32,16,0⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord262,chord267⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord269 : clear ⟨7,2,3,1⟩ [⟨24,14,2⟩,⟨12,4,0⟩,⟨16,8,0⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord261,chord268⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord270 : clear ⟨4,1,3,1⟩ [⟨6,2,0⟩,⟨8,4,0⟩] 32=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord260,chord269⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord271 : clear ⟨1,0,3,1⟩ [⟨4,2,0⟩] 33=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord257,chord270⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord272 : clear ⟨3,1,14,5⟩ [⟨66,46,8⟩,⟨96,68,12⟩,⟨120,88,16⟩,⟨96,80,16⟩,⟨64,32,0⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord273 : clear ⟨14,5,25,9⟩ [⟨308,222,40⟩,⟨132,92,16⟩,⟨192,136,24⟩,⟨240,176,32⟩,⟨192,160,32⟩,⟨128,64,0⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord274 : clear ⟨25,9,11,4⟩ [⟨308,222,40⟩,⟨132,92,16⟩,⟨192,136,24⟩,⟨240,176,32⟩,⟨192,160,32⟩,⟨128,64,0⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord275 : clear ⟨14,5,11,4⟩ [⟨66,46,8⟩,⟨96,68,12⟩,⟨120,88,16⟩,⟨96,80,16⟩,⟨64,32,0⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord273,chord274⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord276 : clear ⟨3,1,11,4⟩ [⟨48,34,6⟩,⟨60,44,8⟩,⟨48,40,8⟩,⟨32,16,0⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord272,chord275⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord277 : clear ⟨11,4,8,3⟩ [⟨48,34,6⟩,⟨60,44,8⟩,⟨48,40,8⟩,⟨32,16,0⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord278 : clear ⟨3,1,8,3⟩ [⟨30,22,4⟩,⟨24,20,4⟩,⟨16,8,0⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord276,chord277⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord279 : clear ⟨8,3,13,5⟩ [⟨80,62,12⟩,⟨60,44,8⟩,⟨48,40,8⟩,⟨32,16,0⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord280 : clear ⟨13,5,5,2⟩ [⟨80,62,12⟩,⟨60,44,8⟩,⟨48,40,8⟩,⟨32,16,0⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord281 : clear ⟨8,3,5,2⟩ [⟨30,22,4⟩,⟨24,20,4⟩,⟨16,8,0⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord279,chord280⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord282 : clear ⟨3,1,5,2⟩ [⟨12,10,2⟩,⟨8,4,0⟩] 32=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord278,chord281⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord283 : clear ⟨5,2,22,9⟩ [⟨170,138,28⟩,⟨240,196,40⟩,⟨280,232,48⟩,⟨160,144,32⟩,⟨192,160,32⟩,⟨128,64,0⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord284 : clear ⟨22,9,17,7⟩ [⟨170,138,28⟩,⟨240,196,40⟩,⟨280,232,48⟩,⟨160,144,32⟩,⟨192,160,32⟩,⟨128,64,0⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord285 : clear ⟨5,2,17,7⟩ [⟨120,98,20⟩,⟨140,116,24⟩,⟨80,72,16⟩,⟨96,80,16⟩,⟨64,32,0⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord283,chord284⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord286 : clear ⟨17,7,12,5⟩ [⟨120,98,20⟩,⟨140,116,24⟩,⟨80,72,16⟩,⟨96,80,16⟩,⟨64,32,0⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord287 : clear ⟨5,2,12,5⟩ [⟨70,58,12⟩,⟨40,36,8⟩,⟨48,40,8⟩,⟨32,16,0⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord285,chord286⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord288 : clear ⟨12,5,7,3⟩ [⟨70,58,12⟩,⟨40,36,8⟩,⟨48,40,8⟩,⟨32,16,0⟩] 30=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord289 : clear ⟨5,2,7,3⟩ [⟨20,18,4⟩,⟨24,20,4⟩,⟨16,8,0⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord287,chord288⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord290 : clear ⟨7,3,30,13⟩ [⟨322,278,60⟩,⟨448,388,84⟩,⟨504,440,96⟩,⟨224,208,48⟩,⟨320,288,64⟩,⟨384,320,64⟩,⟨256,128,0⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord291 : clear ⟨30,13,23,10⟩ [⟨322,278,60⟩,⟨448,388,84⟩,⟨504,440,96⟩,⟨224,208,48⟩,⟨320,288,64⟩,⟨384,320,64⟩,⟨256,128,0⟩] 27=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord292 : clear ⟨7,3,23,10⟩ [⟨224,194,42⟩,⟨252,220,48⟩,⟨112,104,24⟩,⟨160,144,32⟩,⟨192,160,32⟩,⟨128,64,0⟩] 28=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord290,chord291⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord293 : clear ⟨23,10,16,7⟩ [⟨224,194,42⟩,⟨252,220,48⟩,⟨112,104,24⟩,⟨160,144,32⟩,⟨192,160,32⟩,⟨128,64,0⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord294 : clear ⟨7,3,16,7⟩ [⟨126,110,24⟩,⟨56,52,12⟩,⟨80,72,16⟩,⟨96,80,16⟩,⟨64,32,0⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord292,chord293⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord295 : clear ⟨16,7,25,11⟩ [⟨288,254,56⟩,⟨252,220,48⟩,⟨112,104,24⟩,⟨160,144,32⟩,⟨192,160,32⟩,⟨128,64,0⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord296 : clear ⟨25,11,9,4⟩ [⟨288,254,56⟩,⟨252,220,48⟩,⟨112,104,24⟩,⟨160,144,32⟩,⟨192,160,32⟩,⟨128,64,0⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord297 : clear ⟨16,7,9,4⟩ [⟨126,110,24⟩,⟨56,52,12⟩,⟨80,72,16⟩,⟨96,80,16⟩,⟨64,32,0⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord295,chord296⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord298 : clear ⟨7,3,9,4⟩ [⟨28,26,6⟩,⟨40,36,8⟩,⟨48,40,8⟩,⟨32,16,0⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord294,chord297⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord299 : clear ⟨9,4,20,9⟩ [⟨198,178,40⟩,⟨72,68,16⟩,⟨112,104,24⟩,⟨160,144,32⟩,⟨192,160,32⟩,⟨128,64,0⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord300 : clear ⟨20,9,11,5⟩ [⟨198,178,40⟩,⟨72,68,16⟩,⟨112,104,24⟩,⟨160,144,32⟩,⟨192,160,32⟩,⟨128,64,0⟩] 28=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord301 : clear ⟨9,4,11,5⟩ [⟨36,34,8⟩,⟨56,52,12⟩,⟨80,72,16⟩,⟨96,80,16⟩,⟨64,32,0⟩] 29=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord299,chord300⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord302 : clear ⟨11,5,2,1⟩ [⟨36,34,8⟩,⟨56,52,12⟩,⟨80,72,16⟩,⟨96,80,16⟩,⟨64,32,0⟩] 29=true:=by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord303 : clear ⟨9,4,2,1⟩ [⟨28,26,6⟩,⟨40,36,8⟩,⟨48,40,8⟩,⟨32,16,0⟩] 30=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord301,chord302⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord304 : clear ⟨7,3,2,1⟩ [⟨20,18,4⟩,⟨24,20,4⟩,⟨16,8,0⟩] 31=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord298,chord303⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord305 : clear ⟨5,2,2,1⟩ [⟨12,10,2⟩,⟨8,4,0⟩] 32=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord289,chord304⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord306 : clear ⟨3,1,2,1⟩ [⟨4,2,0⟩] 33=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord282,chord305⟩))
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
private theorem chord307 : clear ⟨1,0,2,1⟩ [] 34=true:=by
  rw [clear];exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨chord271,chord306⟩))
def identityCell:Cell:=⟨1,0,0,1⟩
theorem checked_four_cones:cones identityCell 34 2=true:=by
  simp only [cones,Bool.and_eq_true]
  exact ⟨⟨chord54,chord153⟩,⟨chord252,chord307⟩⟩
theorem leaves_chord_band {a b:ℝ} (A:0≤a) (B:0≤b) (e:ℝ):¬Survives a b e 34:=by
  simpa only [identityCell,Cell.x,Cell.y,Nat.cast_zero,Nat.cast_one,zero_mul,one_mul,add_zero,zero_add] using
    (cones_sound 2 34 identityCell (e:=e) A B checked_four_cones)
#print axioms checked_four_cones
#print axioms leaves_chord_band
end MinkowskiSeparation.ChordOscillation


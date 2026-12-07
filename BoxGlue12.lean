import BoxCheck193
import BoxCheck195
import BoxCheck196
import BoxCheck197
import BoxCheck198
import BoxCheck199
import BoxCheck200
import BoxCheck201
import BoxCheck202
import BoxCheck203
import BoxCheck204
import BoxCheck205
import BoxCheck206
import BoxCheck207
import BoxCheck208
import BoxCheck209
import BoxCheck210
import BoxCheck211
import BoxCheck212
import BoxGlue11
namespace MinkowskiProjective.Bounds.Eight
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
theorem joint768 : Cert ws 64 (⟨⟨-16777216,150994944,268435456,67108864⟩,⟨0,167772160,268435456,100663296⟩⟩ : Region) (List.range 256) := divideCert .d joint764 joint767
theorem joint769 : Cert ws 64 (⟨⟨-16777216,134217728,268435456,67108864⟩,⟨0,167772160,268435456,100663296⟩⟩ : Region) (List.range 256) := divideCert .b leaf774 joint768
theorem joint770 : Cert ws 64 (⟨⟨-33554432,134217728,268435456,67108864⟩,⟨0,167772160,268435456,100663296⟩⟩ : Region) (List.range 256) := divideCert .a leaf773 joint769
theorem joint771 : Cert ws 64 (⟨⟨-33554432,134217728,268435456,67108864⟩,⟨0,167772160,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .d joint770 leaf782
theorem joint772 : Cert ws 64 (⟨⟨-33554432,167772160,268435456,67108864⟩,⟨-25165824,176160768,268435456,75497472⟩⟩ : Region) (List.range 256) := divideCert .b leaf783 leaf784
theorem joint773 : Cert ws 64 (⟨⟨-33554432,167772160,268435456,67108864⟩,⟨-25165824,176160768,268435456,83886080⟩⟩ : Region) (List.range 256) := divideCert .d joint772 leaf785
theorem joint774 : Cert ws 64 (⟨⟨-33554432,176160768,268435456,75497472⟩,⟨-25165824,184549376,268435456,83886080⟩⟩ : Region) (List.range 256) := divideCert .b leaf787 leaf788
theorem joint775 : Cert ws 64 (⟨⟨-33554432,176160768,268435456,67108864⟩,⟨-25165824,184549376,268435456,83886080⟩⟩ : Region) (List.range 256) := divideCert .d leaf786 joint774
theorem joint776 : Cert ws 64 (⟨⟨-33554432,167772160,268435456,67108864⟩,⟨-25165824,184549376,268435456,83886080⟩⟩ : Region) (List.range 256) := divideCert .b joint773 joint775
theorem joint777 : Cert ws 64 (⟨⟨-25165824,171966464,268435456,67108864⟩,⟨-20971520,176160768,268435456,75497472⟩⟩ : Region) (List.range 256) := divideCert .d leaf790 leaf791
theorem joint778 : Cert ws 64 (⟨⟨-25165824,167772160,268435456,67108864⟩,⟨-20971520,176160768,268435456,75497472⟩⟩ : Region) (List.range 256) := divideCert .b leaf789 joint777
theorem joint779 : Cert ws 64 (⟨⟨-25165824,167772160,268435456,67108864⟩,⟨-16777216,176160768,268435456,75497472⟩⟩ : Region) (List.range 256) := divideCert .a joint778 leaf792
theorem joint780 : Cert ws 64 (⟨⟨-25165824,167772160,268435456,67108864⟩,⟨-16777216,176160768,268435456,83886080⟩⟩ : Region) (List.range 256) := divideCert .d joint779 leaf793
theorem joint781 : Cert ws 64 (⟨⟨-25165824,176160768,268435456,67108864⟩,⟨-16777216,184549376,268435456,83886080⟩⟩ : Region) (List.range 256) := divideCert .d leaf794 leaf795
theorem joint782 : Cert ws 64 (⟨⟨-25165824,167772160,268435456,67108864⟩,⟨-16777216,184549376,268435456,83886080⟩⟩ : Region) (List.range 256) := divideCert .b joint780 joint781
theorem joint783 : Cert ws 64 (⟨⟨-33554432,167772160,268435456,67108864⟩,⟨-16777216,184549376,268435456,83886080⟩⟩ : Region) (List.range 256) := divideCert .a joint776 joint782
theorem joint784 : Cert ws 64 (⟨⟨-25165824,176160768,268435456,83886080⟩,⟨-16777216,184549376,268435456,100663296⟩⟩ : Region) (List.range 256) := divideCert .d leaf798 leaf799
theorem joint785 : Cert ws 64 (⟨⟨-25165824,167772160,268435456,83886080⟩,⟨-16777216,184549376,268435456,100663296⟩⟩ : Region) (List.range 256) := divideCert .b leaf797 joint784
theorem joint786 : Cert ws 64 (⟨⟨-33554432,167772160,268435456,83886080⟩,⟨-16777216,184549376,268435456,100663296⟩⟩ : Region) (List.range 256) := divideCert .a leaf796 joint785
theorem joint787 : Cert ws 64 (⟨⟨-33554432,167772160,268435456,67108864⟩,⟨-16777216,184549376,268435456,100663296⟩⟩ : Region) (List.range 256) := divideCert .d joint783 joint786
theorem joint788 : Cert ws 64 (⟨⟨-33554432,184549376,268435456,83886080⟩,⟨-25165824,192937984,268435456,92274688⟩⟩ : Region) (List.range 256) := divideCert .b leaf801 leaf802
theorem joint789 : Cert ws 64 (⟨⟨-33554432,184549376,268435456,83886080⟩,⟨-25165824,192937984,268435456,100663296⟩⟩ : Region) (List.range 256) := divideCert .d joint788 leaf803
theorem joint790 : Cert ws 64 (⟨⟨-33554432,184549376,268435456,83886080⟩,⟨-25165824,201326592,268435456,100663296⟩⟩ : Region) (List.range 256) := divideCert .b joint789 leaf804
theorem joint791 : Cert ws 64 (⟨⟨-33554432,184549376,268435456,83886080⟩,⟨-16777216,201326592,268435456,100663296⟩⟩ : Region) (List.range 256) := divideCert .a joint790 leaf805
theorem joint792 : Cert ws 64 (⟨⟨-33554432,184549376,268435456,67108864⟩,⟨-16777216,201326592,268435456,100663296⟩⟩ : Region) (List.range 256) := divideCert .d leaf800 joint791
theorem joint793 : Cert ws 64 (⟨⟨-33554432,167772160,268435456,67108864⟩,⟨-16777216,201326592,268435456,100663296⟩⟩ : Region) (List.range 256) := divideCert .b joint787 joint792
theorem joint794 : Cert ws 64 (⟨⟨-16777216,167772160,268435456,83886080⟩,⟨-8388608,184549376,268435456,100663296⟩⟩ : Region) (List.range 256) := divideCert .b leaf807 leaf808
theorem joint795 : Cert ws 64 (⟨⟨-8388608,167772160,268435456,83886080⟩,⟨0,176160768,268435456,100663296⟩⟩ : Region) (List.range 256) := divideCert .d leaf809 leaf810
theorem joint796 : Cert ws 64 (⟨⟨-8388608,167772160,268435456,83886080⟩,⟨0,184549376,268435456,100663296⟩⟩ : Region) (List.range 256) := divideCert .b joint795 leaf811
theorem joint797 : Cert ws 64 (⟨⟨-16777216,167772160,268435456,83886080⟩,⟨0,184549376,268435456,100663296⟩⟩ : Region) (List.range 256) := divideCert .a joint794 joint796
theorem joint798 : Cert ws 64 (⟨⟨-16777216,167772160,268435456,67108864⟩,⟨0,184549376,268435456,100663296⟩⟩ : Region) (List.range 256) := divideCert .d leaf806 joint797
theorem joint799 : Cert ws 64 (⟨⟨-16777216,167772160,268435456,67108864⟩,⟨0,201326592,268435456,100663296⟩⟩ : Region) (List.range 256) := divideCert .b joint798 leaf812
theorem joint800 : Cert ws 64 (⟨⟨-33554432,167772160,268435456,67108864⟩,⟨0,201326592,268435456,100663296⟩⟩ : Region) (List.range 256) := divideCert .a joint793 joint799
theorem joint801 : Cert ws 64 (⟨⟨-33554432,192937984,268435456,100663296⟩,⟨-25165824,201326592,268435456,109051904⟩⟩ : Region) (List.range 256) := divideCert .a leaf815 leaf816
theorem joint802 : Cert ws 64 (⟨⟨-33554432,192937984,268435456,100663296⟩,⟨-25165824,201326592,268435456,117440512⟩⟩ : Region) (List.range 256) := divideCert .d joint801 leaf817
theorem joint803 : Cert ws 64 (⟨⟨-33554432,184549376,268435456,100663296⟩,⟨-25165824,201326592,268435456,117440512⟩⟩ : Region) (List.range 256) := divideCert .b leaf814 joint802
theorem joint804 : Cert ws 64 (⟨⟨-25165824,184549376,268435456,100663296⟩,⟨-16777216,201326592,268435456,117440512⟩⟩ : Region) (List.range 256) := divideCert .b leaf818 leaf819
theorem joint805 : Cert ws 64 (⟨⟨-33554432,184549376,268435456,100663296⟩,⟨-16777216,201326592,268435456,117440512⟩⟩ : Region) (List.range 256) := divideCert .a joint803 joint804
theorem joint806 : Cert ws 64 (⟨⟨-20971520,192937984,268435456,117440512⟩,⟨-16777216,201326592,268435456,125829120⟩⟩ : Region) (List.range 256) := divideCert .b leaf823 leaf824
theorem joint807 : Cert ws 64 (⟨⟨-25165824,192937984,268435456,117440512⟩,⟨-16777216,201326592,268435456,125829120⟩⟩ : Region) (List.range 256) := divideCert .a leaf822 joint806
theorem joint808 : Cert ws 64 (⟨⟨-20971520,192937984,268435456,125829120⟩,⟨-16777216,201326592,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .b leaf826 leaf827
theorem joint809 : Cert ws 64 (⟨⟨-25165824,192937984,268435456,125829120⟩,⟨-16777216,201326592,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .a leaf825 joint808
theorem joint810 : Cert ws 64 (⟨⟨-25165824,192937984,268435456,117440512⟩,⟨-16777216,201326592,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .d joint807 joint809
theorem joint811 : Cert ws 64 (⟨⟨-25165824,184549376,268435456,117440512⟩,⟨-16777216,201326592,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .b leaf821 joint810
theorem joint812 : Cert ws 64 (⟨⟨-33554432,184549376,268435456,117440512⟩,⟨-16777216,201326592,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .a leaf820 joint811
theorem joint813 : Cert ws 64 (⟨⟨-33554432,184549376,268435456,100663296⟩,⟨-16777216,201326592,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .d joint805 joint812
theorem joint814 : Cert ws 64 (⟨⟨-33554432,167772160,268435456,100663296⟩,⟨-16777216,201326592,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .b leaf813 joint813
theorem joint815 : Cert ws 64 (⟨⟨-16777216,176160768,268435456,100663296⟩,⟨-8388608,184549376,268435456,117440512⟩⟩ : Region) (List.range 256) := divideCert .d leaf829 leaf830
theorem joint816 : Cert ws 64 (⟨⟨-16777216,167772160,268435456,100663296⟩,⟨-8388608,184549376,268435456,117440512⟩⟩ : Region) (List.range 256) := divideCert .b leaf828 joint815
theorem joint817 : Cert ws 64 (⟨⟨-8388608,167772160,268435456,100663296⟩,⟨0,176160768,268435456,109051904⟩⟩ : Region) (List.range 256) := divideCert .a leaf831 leaf832
theorem joint818 : Cert ws 64 (⟨⟨-8388608,167772160,268435456,100663296⟩,⟨0,176160768,268435456,117440512⟩⟩ : Region) (List.range 256) := divideCert .d joint817 leaf833
theorem joint819 : Cert ws 64 (⟨⟨-8388608,176160768,268435456,109051904⟩,⟨0,184549376,268435456,117440512⟩⟩ : Region) (List.range 256) := divideCert .a leaf835 leaf836
theorem joint820 : Cert ws 64 (⟨⟨-8388608,176160768,268435456,100663296⟩,⟨0,184549376,268435456,117440512⟩⟩ : Region) (List.range 256) := divideCert .d leaf834 joint819
theorem joint821 : Cert ws 64 (⟨⟨-8388608,167772160,268435456,100663296⟩,⟨0,184549376,268435456,117440512⟩⟩ : Region) (List.range 256) := divideCert .b joint818 joint820
theorem joint822 : Cert ws 64 (⟨⟨-16777216,167772160,268435456,100663296⟩,⟨0,184549376,268435456,117440512⟩⟩ : Region) (List.range 256) := divideCert .a joint816 joint821
theorem joint823 : Cert ws 64 (⟨⟨-16777216,167772160,268435456,100663296⟩,⟨0,184549376,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .d joint822 leaf837
theorem joint824 : Cert ws 64 (⟨⟨-16777216,184549376,268435456,109051904⟩,⟨-8388608,192937984,268435456,117440512⟩⟩ : Region) (List.range 256) := divideCert .a leaf839 leaf840
theorem joint825 : Cert ws 64 (⟨⟨-16777216,184549376,268435456,100663296⟩,⟨-8388608,192937984,268435456,117440512⟩⟩ : Region) (List.range 256) := divideCert .d leaf838 joint824
theorem joint826 : Cert ws 64 (⟨⟨-16777216,184549376,268435456,100663296⟩,⟨-8388608,201326592,268435456,117440512⟩⟩ : Region) (List.range 256) := divideCert .b joint825 leaf841
theorem joint827 : Cert ws 64 (⟨⟨-16777216,184549376,268435456,100663296⟩,⟨0,201326592,268435456,117440512⟩⟩ : Region) (List.range 256) := divideCert .a joint826 leaf842
theorem joint828 : Cert ws 64 (⟨⟨-16777216,184549376,268435456,117440512⟩,⟨-8388608,192937984,268435456,125829120⟩⟩ : Region) (List.range 256) := divideCert .a leaf843 leaf844
theorem joint829 : Cert ws 64 (⟨⟨-16777216,184549376,268435456,117440512⟩,⟨-8388608,192937984,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .d joint828 leaf845
theorem joint830 : Cert ws 64 (⟨⟨-16777216,192937984,268435456,125829120⟩,⟨-8388608,201326592,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .a leaf847 leaf848
theorem joint831 : Cert ws 64 (⟨⟨-16777216,192937984,268435456,117440512⟩,⟨-8388608,201326592,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .d leaf846 joint830
end MinkowskiProjective.Bounds.Eight

import OMAReductions.R_opg_erdos_szekeres_conjecture_R2
import Mathlib

/-! The nine-point convex pentagon theorem. The finite sign obstruction below is a natural-deduction replay of a CaDiCaL resolution certificate. Its only geometric premises are the four ordered triple-sign rules and positive orientations from the first point. The last section proves these premises by choosing radial coordinates. See Erdős and Szekeres, Compositio Mathematica 2 (1935), 463–470, for the classical problem. -/
namespace NinePointOrder
/-- Signed-clause premises used in the finite obstruction. -/
structure Constraints (v : ℕ → Prop) : Prop where
  c12 : v 1 → v 2 → v 8 → v 29 → ¬v 85 → False
  c24 : v 1 → v 3 → v 9 → v 30 → ¬v 86 → False
  c36 : v 1 → v 4 → v 10 → v 31 → ¬v 87 → False
  c48 : v 1 → v 5 → v 11 → v 32 → ¬v 88 → False
  c60 : v 1 → v 6 → v 12 → v 33 → ¬v 89 → False
  c72 : v 1 → v 7 → v 13 → v 34 → ¬v 90 → False
  c84 : v 2 → v 3 → v 14 → v 35 → ¬v 91 → False
  c96 : v 2 → v 4 → v 15 → v 36 → ¬v 92 → False
  c108 : v 2 → v 5 → v 16 → v 37 → ¬v 93 → False
  c144 : v 3 → v 4 → v 19 → v 40 → ¬v 96 → False
  c156 : v 3 → v 5 → v 20 → v 41 → ¬v 97 → False
  c192 : v 4 → v 5 → v 23 → v 44 → ¬v 100 → False
  c204 : v 4 → v 6 → v 24 → v 45 → ¬v 101 → False
  c228 : v 5 → v 6 → v 26 → v 47 → ¬v 103 → False
  c240 : v 5 → v 7 → v 27 → v 48 → ¬v 104 → False
  c264 : v 8 → v 9 → v 14 → v 50 → ¬v 106 → False
  c276 : v 8 → v 10 → v 15 → v 51 → ¬v 107 → False
  c288 : v 8 → v 11 → v 16 → v 52 → ¬v 108 → False
  c300 : v 8 → v 12 → v 17 → v 53 → ¬v 109 → False
  c312 : v 8 → v 13 → v 18 → v 54 → ¬v 110 → False
  c324 : v 9 → v 10 → v 19 → v 55 → ¬v 111 → False
  c336 : v 9 → v 11 → v 20 → v 56 → ¬v 112 → False
  c348 : v 9 → v 12 → v 21 → v 57 → ¬v 113 → False
  c360 : v 9 → v 13 → v 22 → v 58 → ¬v 114 → False
  c372 : v 10 → v 11 → v 23 → v 59 → ¬v 115 → False
  c384 : v 10 → v 12 → v 24 → v 60 → ¬v 116 → False
  c396 : v 10 → v 13 → v 25 → v 61 → ¬v 117 → False
  c408 : v 11 → v 12 → v 26 → v 62 → ¬v 118 → False
  c420 : v 11 → v 13 → v 27 → v 63 → ¬v 119 → False
  c432 : v 12 → v 13 → v 28 → v 64 → ¬v 120 → False
  c444 : v 14 → v 15 → v 19 → v 65 → ¬v 121 → False
  c456 : v 14 → v 16 → v 20 → v 66 → ¬v 122 → False
  c468 : v 14 → v 17 → v 21 → v 67 → ¬v 123 → False
  c480 : v 14 → v 18 → v 22 → v 68 → ¬v 124 → False
  c492 : v 15 → v 16 → v 23 → v 69 → ¬v 125 → False
  c504 : v 15 → v 17 → v 24 → v 70 → ¬v 126 → False
  c516 : v 15 → v 18 → v 25 → v 71 → ¬v 127 → False
  c528 : v 16 → v 17 → v 26 → v 72 → ¬v 128 → False
  c540 : v 16 → v 18 → v 27 → v 73 → ¬v 129 → False
  c552 : v 17 → v 18 → v 28 → v 74 → ¬v 130 → False
  c564 : v 19 → v 20 → v 23 → v 75 → ¬v 131 → False
  c576 : v 19 → v 21 → v 24 → v 76 → ¬v 132 → False
  c588 : v 19 → v 22 → v 25 → v 77 → ¬v 133 → False
  c600 : v 20 → v 21 → v 26 → v 78 → ¬v 134 → False
  c612 : v 20 → v 22 → v 27 → v 79 → ¬v 135 → False
  c624 : v 21 → v 22 → v 28 → v 80 → ¬v 136 → False
  c636 : v 23 → v 24 → v 26 → v 81 → ¬v 137 → False
  c648 : v 23 → v 25 → v 27 → v 82 → ¬v 138 → False
  c660 : v 24 → v 25 → v 28 → v 83 → ¬v 139 → False
  c672 : v 26 → v 27 → v 28 → v 84 → ¬v 140 → False
  c674 : ¬v 29 → v 30 → ¬v 35 → False
  c675 : v 29 → ¬v 30 → v 50 → False
  c676 : ¬v 29 → v 30 → ¬v 50 → False
  c677 : v 29 → ¬v 35 → v 50 → False
  c678 : ¬v 29 → v 35 → ¬v 50 → False
  c680 : ¬v 30 → v 35 → ¬v 50 → False
  c681 : ¬v 29 → ¬v 30 → ¬v 35 → ¬v 50 → ¬v 141 → False
  c682 : ¬v 29 → ¬v 30 → v 35 → v 50 → ¬v 141 → False
  c683 : v 29 → v 30 → ¬v 35 → ¬v 50 → ¬v 141 → False
  c684 : v 29 → v 30 → v 35 → v 50 → ¬v 141 → False
  c685 : v 29 → ¬v 31 → v 36 → False
  c687 : v 29 → ¬v 31 → v 51 → False
  c688 : ¬v 29 → v 31 → ¬v 51 → False
  c689 : v 29 → ¬v 36 → v 51 → False
  c690 : ¬v 29 → v 36 → ¬v 51 → False
  c693 : ¬v 29 → ¬v 31 → ¬v 36 → ¬v 51 → ¬v 142 → False
  c694 : ¬v 29 → ¬v 31 → v 36 → v 51 → ¬v 142 → False
  c695 : v 29 → v 31 → ¬v 36 → ¬v 51 → ¬v 142 → False
  c696 : v 29 → v 31 → v 36 → v 51 → ¬v 142 → False
  c697 : v 29 → ¬v 32 → v 37 → False
  c699 : v 29 → ¬v 32 → v 52 → False
  c700 : ¬v 29 → v 32 → ¬v 52 → False
  c702 : ¬v 29 → v 37 → ¬v 52 → False
  c703 : v 32 → ¬v 37 → v 52 → False
  c705 : ¬v 29 → ¬v 32 → ¬v 37 → ¬v 52 → ¬v 143 → False
  c706 : ¬v 29 → ¬v 32 → v 37 → v 52 → ¬v 143 → False
  c707 : v 29 → v 32 → ¬v 37 → ¬v 52 → ¬v 143 → False
  c708 : v 29 → v 32 → v 37 → v 52 → ¬v 143 → False
  c712 : ¬v 29 → v 33 → ¬v 53 → False
  c713 : v 29 → ¬v 38 → v 53 → False
  c714 : ¬v 29 → v 38 → ¬v 53 → False
  c717 : ¬v 29 → ¬v 33 → ¬v 38 → ¬v 53 → ¬v 144 → False
  c724 : ¬v 29 → v 34 → ¬v 54 → False
  c726 : ¬v 29 → v 39 → ¬v 54 → False
  c729 : ¬v 29 → ¬v 34 → ¬v 39 → ¬v 54 → ¬v 145 → False
  c733 : v 30 → ¬v 31 → v 40 → False
  c734 : ¬v 30 → v 31 → ¬v 40 → False
  c736 : ¬v 30 → v 31 → ¬v 55 → False
  c737 : v 30 → ¬v 40 → v 55 → False
  c738 : ¬v 30 → v 40 → ¬v 55 → False
  c740 : ¬v 31 → v 40 → ¬v 55 → False
  c741 : ¬v 30 → ¬v 31 → ¬v 40 → ¬v 55 → ¬v 146 → False
  c742 : ¬v 30 → ¬v 31 → v 40 → v 55 → ¬v 146 → False
  c743 : v 30 → v 31 → ¬v 40 → ¬v 55 → ¬v 146 → False
  c744 : v 30 → v 31 → v 40 → v 55 → ¬v 146 → False
  c745 : v 30 → ¬v 32 → v 41 → False
  c746 : ¬v 30 → v 32 → ¬v 41 → False
  c747 : v 30 → ¬v 32 → v 56 → False
  c748 : ¬v 30 → v 32 → ¬v 56 → False
  c749 : v 30 → ¬v 41 → v 56 → False
  c750 : ¬v 30 → v 41 → ¬v 56 → False
  c753 : ¬v 30 → ¬v 32 → ¬v 41 → ¬v 56 → ¬v 147 → False
  c754 : ¬v 30 → ¬v 32 → v 41 → v 56 → ¬v 147 → False
  c755 : v 30 → v 32 → ¬v 41 → ¬v 56 → ¬v 147 → False
  c756 : v 30 → v 32 → v 41 → v 56 → ¬v 147 → False
  c760 : ¬v 30 → v 33 → ¬v 57 → False
  c762 : ¬v 30 → v 42 → ¬v 57 → False
  c765 : ¬v 30 → ¬v 33 → ¬v 42 → ¬v 57 → ¬v 148 → False
  c770 : ¬v 30 → v 34 → ¬v 43 → False
  c774 : ¬v 30 → v 43 → ¬v 58 → False
  c776 : ¬v 34 → v 43 → ¬v 58 → False
  c777 : ¬v 30 → ¬v 34 → ¬v 43 → ¬v 58 → ¬v 149 → False
  c783 : v 31 → ¬v 32 → v 59 → False
  c784 : ¬v 31 → v 32 → ¬v 59 → False
  c785 : v 31 → ¬v 44 → v 59 → False
  c786 : ¬v 31 → v 44 → ¬v 59 → False
  c789 : ¬v 31 → ¬v 32 → ¬v 44 → ¬v 59 → ¬v 150 → False
  c790 : ¬v 31 → ¬v 32 → v 44 → v 59 → ¬v 150 → False
  c792 : v 31 → v 32 → v 44 → v 59 → ¬v 150 → False
  c794 : ¬v 31 → v 33 → ¬v 45 → False
  c795 : v 31 → ¬v 33 → v 60 → False
  c796 : ¬v 31 → v 33 → ¬v 60 → False
  c797 : v 31 → ¬v 45 → v 60 → False
  c798 : ¬v 31 → v 45 → ¬v 60 → False
  c801 : ¬v 31 → ¬v 33 → ¬v 45 → ¬v 60 → ¬v 151 → False
  c802 : ¬v 31 → ¬v 33 → v 45 → v 60 → ¬v 151 → False
  c804 : v 31 → v 33 → v 45 → v 60 → ¬v 151 → False
  c808 : ¬v 31 → v 34 → ¬v 61 → False
  c810 : ¬v 31 → v 46 → ¬v 61 → False
  c813 : ¬v 31 → ¬v 34 → ¬v 46 → ¬v 61 → ¬v 152 → False
  c818 : ¬v 32 → v 33 → ¬v 47 → False
  c819 : v 32 → ¬v 33 → v 62 → False
  c820 : ¬v 32 → v 33 → ¬v 62 → False
  c821 : v 32 → ¬v 47 → v 62 → False
  c822 : ¬v 32 → v 47 → ¬v 62 → False
  c825 : ¬v 32 → ¬v 33 → ¬v 47 → ¬v 62 → ¬v 153 → False
  c828 : v 32 → v 33 → v 47 → v 62 → ¬v 153 → False
  c831 : v 32 → ¬v 34 → v 63 → False
  c832 : ¬v 32 → v 34 → ¬v 63 → False
  c833 : v 32 → ¬v 48 → v 63 → False
  c834 : ¬v 32 → v 48 → ¬v 63 → False
  c837 : ¬v 32 → ¬v 34 → ¬v 48 → ¬v 63 → ¬v 154 → False
  c840 : v 32 → v 34 → v 48 → v 63 → ¬v 154 → False
  c846 : ¬v 33 → v 49 → ¬v 64 → False
  c848 : ¬v 34 → v 49 → ¬v 64 → False
  c849 : ¬v 33 → ¬v 34 → ¬v 49 → ¬v 64 → ¬v 155 → False
  c855 : v 35 → ¬v 36 → v 65 → False
  c856 : ¬v 35 → v 36 → ¬v 65 → False
  c857 : v 35 → ¬v 40 → v 65 → False
  c860 : ¬v 36 → v 40 → ¬v 65 → False
  c861 : ¬v 35 → ¬v 36 → ¬v 40 → ¬v 65 → ¬v 156 → False
  c862 : ¬v 35 → ¬v 36 → v 40 → v 65 → ¬v 156 → False
  c863 : v 35 → v 36 → ¬v 40 → ¬v 65 → ¬v 156 → False
  c864 : v 35 → v 36 → v 40 → v 65 → ¬v 156 → False
  c865 : v 35 → ¬v 37 → v 41 → False
  c866 : ¬v 35 → v 37 → ¬v 41 → False
  c867 : v 35 → ¬v 37 → v 66 → False
  c868 : ¬v 35 → v 37 → ¬v 66 → False
  c869 : v 35 → ¬v 41 → v 66 → False
  c870 : ¬v 35 → v 41 → ¬v 66 → False
  c872 : ¬v 37 → v 41 → ¬v 66 → False
  c873 : ¬v 35 → ¬v 37 → ¬v 41 → ¬v 66 → ¬v 157 → False
  c874 : ¬v 35 → ¬v 37 → v 41 → v 66 → ¬v 157 → False
  c875 : v 35 → v 37 → ¬v 41 → ¬v 66 → ¬v 157 → False
  c876 : v 35 → v 37 → v 41 → v 66 → ¬v 157 → False
  c880 : ¬v 35 → v 38 → ¬v 67 → False
  c882 : ¬v 35 → v 42 → ¬v 67 → False
  c885 : ¬v 35 → ¬v 38 → ¬v 42 → ¬v 67 → ¬v 158 → False
  c894 : ¬v 35 → v 43 → ¬v 68 → False
  c896 : ¬v 39 → v 43 → ¬v 68 → False
  c897 : ¬v 35 → ¬v 39 → ¬v 43 → ¬v 68 → ¬v 159 → False
  c903 : v 36 → ¬v 37 → v 69 → False
  c904 : ¬v 36 → v 37 → ¬v 69 → False
  c905 : v 36 → ¬v 44 → v 69 → False
  c906 : ¬v 36 → v 44 → ¬v 69 → False
  c907 : v 37 → ¬v 44 → v 69 → False
  c909 : ¬v 36 → ¬v 37 → ¬v 44 → ¬v 69 → ¬v 160 → False
  c910 : ¬v 36 → ¬v 37 → v 44 → v 69 → ¬v 160 → False
  c911 : v 36 → v 37 → ¬v 44 → ¬v 69 → ¬v 160 → False
  c912 : v 36 → v 37 → v 44 → v 69 → ¬v 160 → False
  c914 : ¬v 36 → v 38 → ¬v 45 → False
  c916 : ¬v 36 → v 38 → ¬v 70 → False
  c918 : ¬v 36 → v 45 → ¬v 70 → False
  c921 : ¬v 36 → ¬v 38 → ¬v 45 → ¬v 70 → ¬v 161 → False
  c926 : ¬v 36 → v 39 → ¬v 46 → False
  c928 : ¬v 36 → v 39 → ¬v 71 → False
  c930 : ¬v 36 → v 46 → ¬v 71 → False
  c933 : ¬v 36 → ¬v 39 → ¬v 46 → ¬v 71 → ¬v 162 → False
  c938 : ¬v 37 → v 38 → ¬v 47 → False
  c942 : ¬v 37 → v 47 → ¬v 72 → False
  c945 : ¬v 37 → ¬v 38 → ¬v 47 → ¬v 72 → ¬v 163 → False
  c952 : ¬v 37 → v 39 → ¬v 73 → False
  c954 : ¬v 37 → v 48 → ¬v 73 → False
  c957 : ¬v 37 → ¬v 39 → ¬v 48 → ¬v 73 → ¬v 164 → False
  c962 : ¬v 38 → v 39 → ¬v 49 → False
  c969 : ¬v 38 → ¬v 39 → ¬v 49 → ¬v 74 → ¬v 165 → False
  c976 : ¬v 40 → v 41 → ¬v 75 → False
  c978 : ¬v 40 → v 44 → ¬v 75 → False
  c981 : ¬v 40 → ¬v 41 → ¬v 44 → ¬v 75 → ¬v 166 → False
  c982 : ¬v 40 → ¬v 41 → v 44 → v 75 → ¬v 166 → False
  c986 : ¬v 40 → v 42 → ¬v 45 → False
  c988 : ¬v 40 → v 42 → ¬v 76 → False
  c990 : ¬v 40 → v 45 → ¬v 76 → False
  c992 : ¬v 42 → v 45 → ¬v 76 → False
  c993 : ¬v 40 → ¬v 42 → ¬v 45 → ¬v 76 → ¬v 167 → False
  c994 : ¬v 40 → ¬v 42 → v 45 → v 76 → ¬v 167 → False
  c1002 : ¬v 40 → v 46 → ¬v 77 → False
  c1005 : ¬v 40 → ¬v 43 → ¬v 46 → ¬v 77 → ¬v 168 → False
  c1012 : ¬v 41 → v 42 → ¬v 78 → False
  c1014 : ¬v 41 → v 47 → ¬v 78 → False
  c1016 : ¬v 42 → v 47 → ¬v 78 → False
  c1017 : ¬v 41 → ¬v 42 → ¬v 47 → ¬v 78 → ¬v 169 → False
  c1024 : ¬v 41 → v 43 → ¬v 79 → False
  c1026 : ¬v 41 → v 48 → ¬v 79 → False
  c1029 : ¬v 41 → ¬v 43 → ¬v 48 → ¬v 79 → ¬v 170 → False
  c1036 : ¬v 42 → v 43 → ¬v 80 → False
  c1038 : ¬v 42 → v 49 → ¬v 80 → False
  c1041 : ¬v 42 → ¬v 43 → ¬v 49 → ¬v 80 → ¬v 171 → False
  c1045 : v 44 → ¬v 45 → v 47 → False
  c1048 : ¬v 44 → v 45 → ¬v 81 → False
  c1050 : ¬v 44 → v 47 → ¬v 81 → False
  c1052 : ¬v 45 → v 47 → ¬v 81 → False
  c1053 : ¬v 44 → ¬v 45 → ¬v 47 → ¬v 81 → ¬v 172 → False
  c1060 : ¬v 44 → v 46 → ¬v 82 → False
  c1062 : ¬v 44 → v 48 → ¬v 82 → False
  c1065 : ¬v 44 → ¬v 46 → ¬v 48 → ¬v 82 → ¬v 173 → False
  c1070 : ¬v 45 → v 46 → ¬v 49 → False
  c1074 : ¬v 45 → v 49 → ¬v 83 → False
  c1077 : ¬v 45 → ¬v 46 → ¬v 49 → ¬v 83 → ¬v 174 → False
  c1086 : ¬v 47 → v 49 → ¬v 84 → False
  c1089 : ¬v 47 → ¬v 48 → ¬v 49 → ¬v 84 → ¬v 175 → False
  c1095 : v 50 → ¬v 51 → v 65 → False
  c1096 : ¬v 50 → v 51 → ¬v 65 → False
  c1098 : ¬v 50 → v 55 → ¬v 65 → False
  c1099 : v 51 → ¬v 55 → v 65 → False
  c1100 : ¬v 51 → v 55 → ¬v 65 → False
  c1101 : ¬v 50 → ¬v 51 → ¬v 55 → ¬v 65 → ¬v 176 → False
  c1102 : ¬v 50 → ¬v 51 → v 55 → v 65 → ¬v 176 → False
  c1103 : v 50 → v 51 → ¬v 55 → ¬v 65 → ¬v 176 → False
  c1104 : v 50 → v 51 → v 55 → v 65 → ¬v 176 → False
  c1105 : v 50 → ¬v 52 → v 56 → False
  c1106 : ¬v 50 → v 52 → ¬v 56 → False
  c1107 : v 50 → ¬v 52 → v 66 → False
  c1108 : ¬v 50 → v 52 → ¬v 66 → False
  c1109 : v 50 → ¬v 56 → v 66 → False
  c1110 : ¬v 50 → v 56 → ¬v 66 → False
  c1112 : ¬v 52 → v 56 → ¬v 66 → False
  c1113 : ¬v 50 → ¬v 52 → ¬v 56 → ¬v 66 → ¬v 177 → False
  c1114 : ¬v 50 → ¬v 52 → v 56 → v 66 → ¬v 177 → False
  c1115 : v 50 → v 52 → ¬v 56 → ¬v 66 → ¬v 177 → False
  c1116 : v 50 → v 52 → v 56 → v 66 → ¬v 177 → False
  c1118 : ¬v 50 → v 53 → ¬v 57 → False
  c1119 : v 50 → ¬v 53 → v 67 → False
  c1120 : ¬v 50 → v 53 → ¬v 67 → False
  c1121 : v 50 → ¬v 57 → v 67 → False
  c1122 : ¬v 50 → v 57 → ¬v 67 → False
  c1123 : v 53 → ¬v 57 → v 67 → False
  c1124 : ¬v 53 → v 57 → ¬v 67 → False
  c1125 : ¬v 50 → ¬v 53 → ¬v 57 → ¬v 67 → ¬v 178 → False
  c1126 : ¬v 50 → ¬v 53 → v 57 → v 67 → ¬v 178 → False
  c1127 : v 50 → v 53 → ¬v 57 → ¬v 67 → ¬v 178 → False
  c1128 : v 50 → v 53 → v 57 → v 67 → ¬v 178 → False
  c1131 : v 50 → ¬v 54 → v 68 → False
  c1132 : ¬v 50 → v 54 → ¬v 68 → False
  c1134 : ¬v 50 → v 58 → ¬v 68 → False
  c1135 : v 54 → ¬v 58 → v 68 → False
  c1137 : ¬v 50 → ¬v 54 → ¬v 58 → ¬v 68 → ¬v 179 → False
  c1140 : v 50 → v 54 → v 58 → v 68 → ¬v 179 → False
  c1142 : ¬v 51 → v 52 → ¬v 59 → False
  c1143 : v 51 → ¬v 52 → v 69 → False
  c1144 : ¬v 51 → v 52 → ¬v 69 → False
  c1145 : v 51 → ¬v 59 → v 69 → False
  c1146 : ¬v 51 → v 59 → ¬v 69 → False
  c1148 : ¬v 52 → v 59 → ¬v 69 → False
  c1149 : ¬v 51 → ¬v 52 → ¬v 59 → ¬v 69 → ¬v 180 → False
  c1150 : ¬v 51 → ¬v 52 → v 59 → v 69 → ¬v 180 → False
  c1151 : v 51 → v 52 → ¬v 59 → ¬v 69 → ¬v 180 → False
  c1152 : v 51 → v 52 → v 59 → v 69 → ¬v 180 → False
  c1153 : v 51 → ¬v 53 → v 60 → False
  c1154 : ¬v 51 → v 53 → ¬v 60 → False
  c1155 : v 51 → ¬v 53 → v 70 → False
  c1156 : ¬v 51 → v 53 → ¬v 70 → False
  c1157 : v 51 → ¬v 60 → v 70 → False
  c1158 : ¬v 51 → v 60 → ¬v 70 → False
  c1160 : ¬v 53 → v 60 → ¬v 70 → False
  c1161 : ¬v 51 → ¬v 53 → ¬v 60 → ¬v 70 → ¬v 181 → False
  c1162 : ¬v 51 → ¬v 53 → v 60 → v 70 → ¬v 181 → False
  c1163 : v 51 → v 53 → ¬v 60 → ¬v 70 → ¬v 181 → False
  c1164 : v 51 → v 53 → v 60 → v 70 → ¬v 181 → False
  c1167 : v 51 → ¬v 54 → v 71 → False
  c1168 : ¬v 51 → v 54 → ¬v 71 → False
  c1169 : v 51 → ¬v 61 → v 71 → False
  c1170 : ¬v 51 → v 61 → ¬v 71 → False
  c1173 : ¬v 51 → ¬v 54 → ¬v 61 → ¬v 71 → ¬v 182 → False
  c1176 : v 51 → v 54 → v 61 → v 71 → ¬v 182 → False
  c1178 : ¬v 52 → v 53 → ¬v 62 → False
  c1179 : v 52 → ¬v 53 → v 72 → False
  c1180 : ¬v 52 → v 53 → ¬v 72 → False
  c1181 : v 52 → ¬v 62 → v 72 → False
  c1182 : ¬v 52 → v 62 → ¬v 72 → False
  c1184 : ¬v 53 → v 62 → ¬v 72 → False
  c1185 : ¬v 52 → ¬v 53 → ¬v 62 → ¬v 72 → ¬v 183 → False
  c1186 : ¬v 52 → ¬v 53 → v 62 → v 72 → ¬v 183 → False
  c1187 : v 52 → v 53 → ¬v 62 → ¬v 72 → ¬v 183 → False
  c1188 : v 52 → v 53 → v 62 → v 72 → ¬v 183 → False
  c1189 : v 52 → ¬v 54 → v 63 → False
  c1190 : ¬v 52 → v 54 → ¬v 63 → False
  c1191 : v 52 → ¬v 54 → v 73 → False
  c1192 : ¬v 52 → v 54 → ¬v 73 → False
  c1193 : v 52 → ¬v 63 → v 73 → False
  c1194 : ¬v 52 → v 63 → ¬v 73 → False
  c1196 : ¬v 54 → v 63 → ¬v 73 → False
  c1197 : ¬v 52 → ¬v 54 → ¬v 63 → ¬v 73 → ¬v 184 → False
  c1200 : v 52 → v 54 → v 63 → v 73 → ¬v 184 → False
  c1202 : ¬v 53 → v 54 → ¬v 64 → False
  c1204 : ¬v 53 → v 54 → ¬v 74 → False
  c1206 : ¬v 53 → v 64 → ¬v 74 → False
  c1208 : ¬v 54 → v 64 → ¬v 74 → False
  c1209 : ¬v 53 → ¬v 54 → ¬v 64 → ¬v 74 → ¬v 185 → False
  c1214 : ¬v 55 → v 56 → ¬v 59 → False
  c1215 : v 55 → ¬v 56 → v 75 → False
  c1216 : ¬v 55 → v 56 → ¬v 75 → False
  c1217 : v 55 → ¬v 59 → v 75 → False
  c1218 : ¬v 55 → v 59 → ¬v 75 → False
  c1219 : v 56 → ¬v 59 → v 75 → False
  c1221 : ¬v 55 → ¬v 56 → ¬v 59 → ¬v 75 → ¬v 186 → False
  c1222 : ¬v 55 → ¬v 56 → v 59 → v 75 → ¬v 186 → False
  c1223 : v 55 → v 56 → ¬v 59 → ¬v 75 → ¬v 186 → False
  c1224 : v 55 → v 56 → v 59 → v 75 → ¬v 186 → False
  c1227 : v 55 → ¬v 57 → v 76 → False
  c1228 : ¬v 55 → v 57 → ¬v 76 → False
  c1229 : v 55 → ¬v 60 → v 76 → False
  c1230 : ¬v 55 → v 60 → ¬v 76 → False
  c1231 : v 57 → ¬v 60 → v 76 → False
  c1232 : ¬v 57 → v 60 → ¬v 76 → False
  c1233 : ¬v 55 → ¬v 57 → ¬v 60 → ¬v 76 → ¬v 187 → False
  c1234 : ¬v 55 → ¬v 57 → v 60 → v 76 → ¬v 187 → False
  c1236 : v 55 → v 57 → v 60 → v 76 → ¬v 187 → False
  c1245 : ¬v 55 → ¬v 58 → ¬v 61 → ¬v 77 → ¬v 188 → False
  c1250 : ¬v 56 → v 57 → ¬v 62 → False
  c1251 : v 56 → ¬v 57 → v 78 → False
  c1252 : ¬v 56 → v 57 → ¬v 78 → False
  c1253 : v 56 → ¬v 62 → v 78 → False
  c1254 : ¬v 56 → v 62 → ¬v 78 → False
  c1255 : v 57 → ¬v 62 → v 78 → False
  c1256 : ¬v 57 → v 62 → ¬v 78 → False
  c1257 : ¬v 56 → ¬v 57 → ¬v 62 → ¬v 78 → ¬v 189 → False
  c1259 : v 56 → v 57 → ¬v 62 → ¬v 78 → ¬v 189 → False
  c1260 : v 56 → v 57 → v 62 → v 78 → ¬v 189 → False
  c1264 : ¬v 56 → v 58 → ¬v 79 → False
  c1265 : v 56 → ¬v 63 → v 79 → False
  c1266 : ¬v 56 → v 63 → ¬v 79 → False
  c1269 : ¬v 56 → ¬v 58 → ¬v 63 → ¬v 79 → ¬v 190 → False
  c1274 : ¬v 57 → v 58 → ¬v 64 → False
  c1276 : ¬v 57 → v 58 → ¬v 80 → False
  c1278 : ¬v 57 → v 64 → ¬v 80 → False
  c1281 : ¬v 57 → ¬v 58 → ¬v 64 → ¬v 80 → ¬v 191 → False
  c1286 : ¬v 59 → v 60 → ¬v 62 → False
  c1287 : v 59 → ¬v 60 → v 81 → False
  c1288 : ¬v 59 → v 60 → ¬v 81 → False
  c1289 : v 59 → ¬v 62 → v 81 → False
  c1290 : ¬v 59 → v 62 → ¬v 81 → False
  c1291 : v 60 → ¬v 62 → v 81 → False
  c1293 : ¬v 59 → ¬v 60 → ¬v 62 → ¬v 81 → ¬v 192 → False
  c1294 : ¬v 59 → ¬v 60 → v 62 → v 81 → ¬v 192 → False
  c1295 : v 59 → v 60 → ¬v 62 → ¬v 81 → ¬v 192 → False
  c1296 : v 59 → v 60 → v 62 → v 81 → ¬v 192 → False
  c1300 : ¬v 59 → v 61 → ¬v 82 → False
  c1302 : ¬v 59 → v 63 → ¬v 82 → False
  c1305 : ¬v 59 → ¬v 61 → ¬v 63 → ¬v 82 → ¬v 193 → False
  c1312 : ¬v 60 → v 61 → ¬v 83 → False
  c1314 : ¬v 60 → v 64 → ¬v 83 → False
  c1317 : ¬v 60 → ¬v 61 → ¬v 64 → ¬v 83 → ¬v 194 → False
  c1323 : v 62 → ¬v 63 → v 84 → False
  c1324 : ¬v 62 → v 63 → ¬v 84 → False
  c1325 : v 62 → ¬v 64 → v 84 → False
  c1326 : ¬v 62 → v 64 → ¬v 84 → False
  c1328 : ¬v 63 → v 64 → ¬v 84 → False
  c1329 : ¬v 62 → ¬v 63 → ¬v 64 → ¬v 84 → ¬v 195 → False
  c1332 : v 62 → v 63 → v 64 → v 84 → ¬v 195 → False
  c1333 : v 65 → ¬v 66 → v 69 → False
  c1334 : ¬v 65 → v 66 → ¬v 69 → False
  c1335 : v 65 → ¬v 66 → v 75 → False
  c1336 : ¬v 65 → v 66 → ¬v 75 → False
  c1337 : v 65 → ¬v 69 → v 75 → False
  c1338 : ¬v 65 → v 69 → ¬v 75 → False
  c1339 : v 66 → ¬v 69 → v 75 → False
  c1340 : ¬v 66 → v 69 → ¬v 75 → False
  c1341 : ¬v 65 → ¬v 66 → ¬v 69 → ¬v 75 → ¬v 196 → False
  c1342 : ¬v 65 → ¬v 66 → v 69 → v 75 → ¬v 196 → False
  c1343 : v 65 → v 66 → ¬v 69 → ¬v 75 → ¬v 196 → False
  c1344 : v 65 → v 66 → v 69 → v 75 → ¬v 196 → False
  c1345 : v 65 → ¬v 67 → v 70 → False
  c1346 : ¬v 65 → v 67 → ¬v 70 → False
  c1347 : v 65 → ¬v 67 → v 76 → False
  c1348 : ¬v 65 → v 67 → ¬v 76 → False
  c1349 : v 65 → ¬v 70 → v 76 → False
  c1350 : ¬v 65 → v 70 → ¬v 76 → False
  c1351 : v 67 → ¬v 70 → v 76 → False
  c1352 : ¬v 67 → v 70 → ¬v 76 → False
  c1353 : ¬v 65 → ¬v 67 → ¬v 70 → ¬v 76 → ¬v 197 → False
  c1354 : ¬v 65 → ¬v 67 → v 70 → v 76 → ¬v 197 → False
  c1355 : v 65 → v 67 → ¬v 70 → ¬v 76 → ¬v 197 → False
  c1356 : v 65 → v 67 → v 70 → v 76 → ¬v 197 → False
  c1360 : ¬v 65 → v 68 → ¬v 77 → False
  c1362 : ¬v 65 → v 71 → ¬v 77 → False
  c1364 : ¬v 68 → v 71 → ¬v 77 → False
  c1365 : ¬v 65 → ¬v 68 → ¬v 71 → ¬v 77 → ¬v 198 → False
  c1366 : ¬v 65 → ¬v 68 → v 71 → v 77 → ¬v 198 → False
  c1367 : v 65 → v 68 → ¬v 71 → ¬v 77 → ¬v 198 → False
  c1369 : v 66 → ¬v 67 → v 72 → False
  c1370 : ¬v 66 → v 67 → ¬v 72 → False
  c1371 : v 66 → ¬v 67 → v 78 → False
  c1373 : v 66 → ¬v 72 → v 78 → False
  c1374 : ¬v 66 → v 72 → ¬v 78 → False
  c1375 : v 67 → ¬v 72 → v 78 → False
  c1376 : ¬v 67 → v 72 → ¬v 78 → False
  c1377 : ¬v 66 → ¬v 67 → ¬v 72 → ¬v 78 → ¬v 199 → False
  c1378 : ¬v 66 → ¬v 67 → v 72 → v 78 → ¬v 199 → False
  c1379 : v 66 → v 67 → ¬v 72 → ¬v 78 → ¬v 199 → False
  c1380 : v 66 → v 67 → v 72 → v 78 → ¬v 199 → False
  c1381 : v 66 → ¬v 68 → v 73 → False
  c1382 : ¬v 66 → v 68 → ¬v 73 → False
  c1384 : ¬v 66 → v 68 → ¬v 79 → False
  c1385 : v 66 → ¬v 73 → v 79 → False
  c1386 : ¬v 66 → v 73 → ¬v 79 → False
  c1389 : ¬v 66 → ¬v 68 → ¬v 73 → ¬v 79 → ¬v 200 → False
  c1390 : ¬v 66 → ¬v 68 → v 73 → v 79 → ¬v 200 → False
  c1391 : v 66 → v 68 → ¬v 73 → ¬v 79 → ¬v 200 → False
  c1394 : ¬v 67 → v 68 → ¬v 74 → False
  c1395 : v 67 → ¬v 68 → v 80 → False
  c1396 : ¬v 67 → v 68 → ¬v 80 → False
  c1397 : v 67 → ¬v 74 → v 80 → False
  c1398 : ¬v 67 → v 74 → ¬v 80 → False
  c1401 : ¬v 67 → ¬v 68 → ¬v 74 → ¬v 80 → ¬v 201 → False
  c1402 : ¬v 67 → ¬v 68 → v 74 → v 80 → ¬v 201 → False
  c1403 : v 67 → v 68 → ¬v 74 → ¬v 80 → ¬v 201 → False
  c1404 : v 67 → v 68 → v 74 → v 80 → ¬v 201 → False
  c1405 : v 69 → ¬v 70 → v 72 → False
  c1406 : ¬v 69 → v 70 → ¬v 72 → False
  c1407 : v 69 → ¬v 70 → v 81 → False
  c1408 : ¬v 69 → v 70 → ¬v 81 → False
  c1409 : v 69 → ¬v 72 → v 81 → False
  c1410 : ¬v 69 → v 72 → ¬v 81 → False
  c1411 : v 70 → ¬v 72 → v 81 → False
  c1412 : ¬v 70 → v 72 → ¬v 81 → False
  c1413 : ¬v 69 → ¬v 70 → ¬v 72 → ¬v 81 → ¬v 202 → False
  c1414 : ¬v 69 → ¬v 70 → v 72 → v 81 → ¬v 202 → False
  c1415 : v 69 → v 70 → ¬v 72 → ¬v 81 → ¬v 202 → False
  c1416 : v 69 → v 70 → v 72 → v 81 → ¬v 202 → False
  c1417 : v 69 → ¬v 71 → v 73 → False
  c1418 : ¬v 69 → v 71 → ¬v 73 → False
  c1421 : v 69 → ¬v 73 → v 82 → False
  c1422 : ¬v 69 → v 73 → ¬v 82 → False
  c1425 : ¬v 69 → ¬v 71 → ¬v 73 → ¬v 82 → ¬v 203 → False
  c1426 : ¬v 69 → ¬v 71 → v 73 → v 82 → ¬v 203 → False
  c1427 : v 69 → v 71 → ¬v 73 → ¬v 82 → ¬v 203 → False
  c1428 : v 69 → v 71 → v 73 → v 82 → ¬v 203 → False
  c1429 : v 70 → ¬v 71 → v 74 → False
  c1431 : v 70 → ¬v 71 → v 83 → False
  c1432 : ¬v 70 → v 71 → ¬v 83 → False
  c1433 : v 70 → ¬v 74 → v 83 → False
  c1434 : ¬v 70 → v 74 → ¬v 83 → False
  c1437 : ¬v 70 → ¬v 71 → ¬v 74 → ¬v 83 → ¬v 204 → False
  c1438 : ¬v 70 → ¬v 71 → v 74 → v 83 → ¬v 204 → False
  c1439 : v 70 → v 71 → ¬v 74 → ¬v 83 → ¬v 204 → False
  c1440 : v 70 → v 71 → v 74 → v 83 → ¬v 204 → False
  c1442 : ¬v 72 → v 73 → ¬v 74 → False
  c1443 : v 72 → ¬v 73 → v 84 → False
  c1444 : ¬v 72 → v 73 → ¬v 84 → False
  c1445 : v 72 → ¬v 74 → v 84 → False
  c1446 : ¬v 72 → v 74 → ¬v 84 → False
  c1448 : ¬v 73 → v 74 → ¬v 84 → False
  c1449 : ¬v 72 → ¬v 73 → ¬v 74 → ¬v 84 → ¬v 205 → False
  c1450 : ¬v 72 → ¬v 73 → v 74 → v 84 → ¬v 205 → False
  c1451 : v 72 → v 73 → ¬v 74 → ¬v 84 → ¬v 205 → False
  c1452 : v 72 → v 73 → v 74 → v 84 → ¬v 205 → False
  c1453 : v 75 → ¬v 76 → v 78 → False
  c1454 : ¬v 75 → v 76 → ¬v 78 → False
  c1455 : v 75 → ¬v 76 → v 81 → False
  c1456 : ¬v 75 → v 76 → ¬v 81 → False
  c1457 : v 75 → ¬v 78 → v 81 → False
  c1458 : ¬v 75 → v 78 → ¬v 81 → False
  c1459 : v 76 → ¬v 78 → v 81 → False
  c1460 : ¬v 76 → v 78 → ¬v 81 → False
  c1461 : ¬v 75 → ¬v 76 → ¬v 78 → ¬v 81 → ¬v 206 → False
  c1462 : ¬v 75 → ¬v 76 → v 78 → v 81 → ¬v 206 → False
  c1463 : v 75 → v 76 → ¬v 78 → ¬v 81 → ¬v 206 → False
  c1464 : v 75 → v 76 → v 78 → v 81 → ¬v 206 → False
  c1465 : v 75 → ¬v 77 → v 79 → False
  c1466 : ¬v 75 → v 77 → ¬v 79 → False
  c1467 : v 75 → ¬v 77 → v 82 → False
  c1468 : ¬v 75 → v 77 → ¬v 82 → False
  c1469 : v 75 → ¬v 79 → v 82 → False
  c1470 : ¬v 75 → v 79 → ¬v 82 → False
  c1473 : ¬v 75 → ¬v 77 → ¬v 79 → ¬v 82 → ¬v 207 → False
  c1474 : ¬v 75 → ¬v 77 → v 79 → v 82 → ¬v 207 → False
  c1475 : v 75 → v 77 → ¬v 79 → ¬v 82 → ¬v 207 → False
  c1476 : v 75 → v 77 → v 79 → v 82 → ¬v 207 → False
  c1477 : v 76 → ¬v 77 → v 80 → False
  c1478 : ¬v 76 → v 77 → ¬v 80 → False
  c1479 : v 76 → ¬v 77 → v 83 → False
  c1481 : v 76 → ¬v 80 → v 83 → False
  c1482 : ¬v 76 → v 80 → ¬v 83 → False
  c1485 : ¬v 76 → ¬v 77 → ¬v 80 → ¬v 83 → ¬v 208 → False
  c1486 : ¬v 76 → ¬v 77 → v 80 → v 83 → ¬v 208 → False
  c1487 : v 76 → v 77 → ¬v 80 → ¬v 83 → ¬v 208 → False
  c1488 : v 76 → v 77 → v 80 → v 83 → ¬v 208 → False
  c1491 : v 78 → ¬v 79 → v 84 → False
  c1492 : ¬v 78 → v 79 → ¬v 84 → False
  c1493 : v 78 → ¬v 80 → v 84 → False
  c1494 : ¬v 78 → v 80 → ¬v 84 → False
  c1497 : ¬v 78 → ¬v 79 → ¬v 80 → ¬v 84 → ¬v 209 → False
  c1498 : ¬v 78 → ¬v 79 → v 80 → v 84 → ¬v 209 → False
  c1499 : v 78 → v 79 → ¬v 80 → ¬v 84 → ¬v 209 → False
  c1500 : v 78 → v 79 → v 80 → v 84 → ¬v 209 → False
  c1501 : v 81 → ¬v 82 → v 83 → False
  c1502 : ¬v 81 → v 82 → ¬v 83 → False
  c1503 : v 81 → ¬v 82 → v 84 → False
  c1504 : ¬v 81 → v 82 → ¬v 84 → False
  c1505 : v 81 → ¬v 83 → v 84 → False
  c1506 : ¬v 81 → v 83 → ¬v 84 → False
  c1509 : ¬v 81 → ¬v 82 → ¬v 83 → ¬v 84 → ¬v 210 → False
  c1510 : ¬v 81 → ¬v 82 → v 83 → v 84 → ¬v 210 → False
  c1511 : v 81 → v 82 → ¬v 83 → ¬v 84 → ¬v 210 → False
  c1512 : v 81 → v 82 → v 83 → v 84 → ¬v 210 → False
  c1513 : v 85 → v 86 → v 91 → v 106 → v 141 → False
  c1514 : v 85 → v 87 → v 92 → v 107 → v 142 → False
  c1515 : v 85 → v 88 → v 93 → v 108 → v 143 → False
  c1518 : v 86 → v 87 → v 96 → v 111 → v 146 → False
  c1519 : v 86 → v 88 → v 97 → v 112 → v 147 → False
  c1522 : v 87 → v 88 → v 100 → v 115 → v 150 → False
  c1523 : v 87 → v 89 → v 101 → v 116 → v 151 → False
  c1525 : v 88 → v 89 → v 103 → v 118 → v 153 → False
  c1526 : v 88 → v 90 → v 104 → v 119 → v 154 → False
  c1528 : v 91 → v 92 → v 96 → v 121 → v 156 → False
  c1529 : v 91 → v 93 → v 97 → v 122 → v 157 → False
  c1532 : v 92 → v 93 → v 100 → v 125 → v 160 → False
  c1548 : v 106 → v 107 → v 111 → v 121 → v 176 → False
  c1549 : v 106 → v 108 → v 112 → v 122 → v 177 → False
  c1550 : v 106 → v 109 → v 113 → v 123 → v 178 → False
  c1551 : v 106 → v 110 → v 114 → v 124 → v 179 → False
  c1552 : v 107 → v 108 → v 115 → v 125 → v 180 → False
  c1553 : v 107 → v 109 → v 116 → v 126 → v 181 → False
  c1554 : v 107 → v 110 → v 117 → v 127 → v 182 → False
  c1555 : v 108 → v 109 → v 118 → v 128 → v 183 → False
  c1556 : v 108 → v 110 → v 119 → v 129 → v 184 → False
  c1558 : v 111 → v 112 → v 115 → v 131 → v 186 → False
  c1559 : v 111 → v 113 → v 116 → v 132 → v 187 → False
  c1561 : v 112 → v 113 → v 118 → v 134 → v 189 → False
  c1564 : v 115 → v 116 → v 118 → v 137 → v 192 → False
  c1567 : v 118 → v 119 → v 120 → v 140 → v 195 → False
  c1568 : v 121 → v 122 → v 125 → v 131 → v 196 → False
  c1569 : v 121 → v 123 → v 126 → v 132 → v 197 → False
  c1571 : v 122 → v 123 → v 128 → v 134 → v 199 → False
  c1572 : v 122 → v 124 → v 129 → v 135 → v 200 → False
  c1573 : v 123 → v 124 → v 130 → v 136 → v 201 → False
  c1574 : v 125 → v 126 → v 128 → v 137 → v 202 → False
  c1575 : v 125 → v 127 → v 129 → v 138 → v 203 → False
  c1576 : v 126 → v 127 → v 130 → v 139 → v 204 → False
  c1577 : v 128 → v 129 → v 130 → v 140 → v 205 → False
  c1578 : v 131 → v 132 → v 134 → v 137 → v 206 → False
  c1579 : v 131 → v 133 → v 135 → v 138 → v 207 → False
  c1580 : v 132 → v 133 → v 136 → v 139 → v 208 → False
  c1581 : v 134 → v 135 → v 136 → v 140 → v 209 → False
  c1582 : v 137 → v 138 → v 139 → v 140 → v 210 → False
  c1583 : v 141 → v 142 → v 146 → v 156 → v 176 → False
  c1584 : v 141 → v 143 → v 147 → v 157 → v 177 → False
  c1585 : v 141 → v 144 → v 148 → v 158 → v 178 → False
  c1586 : v 141 → v 145 → v 149 → v 159 → v 179 → False
  c1587 : v 142 → v 143 → v 150 → v 160 → v 180 → False
  c1588 : v 142 → v 144 → v 151 → v 161 → v 181 → False
  c1589 : v 142 → v 145 → v 152 → v 162 → v 182 → False
  c1590 : v 143 → v 144 → v 153 → v 163 → v 183 → False
  c1591 : v 143 → v 145 → v 154 → v 164 → v 184 → False
  c1592 : v 144 → v 145 → v 155 → v 165 → v 185 → False
  c1593 : v 146 → v 147 → v 150 → v 166 → v 186 → False
  c1594 : v 146 → v 148 → v 151 → v 167 → v 187 → False
  c1598 : v 148 → v 149 → v 155 → v 171 → v 191 → False
  c1601 : v 151 → v 152 → v 155 → v 174 → v 194 → False
  c1602 : v 153 → v 154 → v 155 → v 175 → v 195 → False
  c1605 : v 156 → v 159 → v 162 → v 168 → v 198 → False
  c1609 : v 160 → v 161 → v 163 → v 172 → v 202 → False
  c1611 : v 161 → v 162 → v 165 → v 174 → v 204 → False
  c1612 : v 163 → v 164 → v 165 → v 175 → v 205 → False
  c1613 : v 166 → v 167 → v 169 → v 172 → v 206 → False
  c1616 : v 169 → v 170 → v 171 → v 175 → v 209 → False
  c1617 : v 172 → v 173 → v 174 → v 175 → v 210 → False
  c1618 : v 176 → v 177 → v 180 → v 186 → v 196 → False
  c1619 : v 176 → v 178 → v 181 → v 187 → v 197 → False
  c1621 : v 177 → v 178 → v 183 → v 189 → v 199 → False
  c1622 : v 177 → v 179 → v 184 → v 190 → v 200 → False
  c1623 : v 178 → v 179 → v 185 → v 191 → v 201 → False
  c1624 : v 180 → v 181 → v 183 → v 192 → v 202 → False
  c1626 : v 181 → v 182 → v 185 → v 194 → v 204 → False
  c1627 : v 183 → v 184 → v 185 → v 195 → v 205 → False
  c1628 : v 186 → v 187 → v 189 → v 192 → v 206 → False
  c1629 : v 186 → v 188 → v 190 → v 193 → v 207 → False
  c1631 : v 189 → v 190 → v 191 → v 195 → v 209 → False
  c1632 : v 192 → v 193 → v 194 → v 195 → v 210 → False
  c1633 : v 196 → v 197 → v 199 → v 202 → v 206 → False
  c1635 : v 197 → v 198 → v 201 → v 204 → v 208 → False
  c1636 : v 199 → v 200 → v 201 → v 205 → v 209 → False
  c1637 : v 202 → v 203 → v 204 → v 205 → v 210 → False
  c1638 : v 206 → v 207 → v 208 → v 209 → v 210 → False
  c1639 : ¬v 1 → False
  c1640 : ¬v 2 → False
  c1641 : ¬v 3 → False
  c1642 : ¬v 4 → False
  c1643 : ¬v 5 → False
  c1644 : ¬v 6 → False
  c1645 : ¬v 7 → False
  c1646 : ¬v 8 → False
  c1647 : ¬v 9 → False
  c1648 : ¬v 10 → False
  c1649 : ¬v 11 → False
  c1650 : ¬v 12 → False
  c1651 : ¬v 13 → False
  c1652 : ¬v 14 → False
  c1653 : ¬v 15 → False
  c1654 : ¬v 16 → False
  c1655 : ¬v 17 → False
  c1656 : ¬v 18 → False
  c1657 : ¬v 19 → False
  c1658 : ¬v 20 → False
  c1659 : ¬v 21 → False
  c1660 : ¬v 22 → False
  c1661 : ¬v 23 → False
  c1662 : ¬v 24 → False
  c1663 : ¬v 25 → False
  c1664 : ¬v 26 → False
  c1665 : ¬v 27 → False
  c1666 : ¬v 28 → False

section
variable {v : ℕ → Prop} (h : Constraints v)
include h

private theorem c1670 : ¬v 67 → v 69 → ¬v 70 → ¬v 72 → v 75 → ¬v 76 → ¬v 78 → ¬v 197 → ¬v 196 → ¬v 199 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  have b0 : v 65 := Classical.byContradiction fun u => h.c1353 u a0 a2 a5 a7
  have b1 : v 66 := Classical.byContradiction fun u => h.c1377 u a0 a3 a6 a9
  exact h.c1344 b0 b1 a1 a4 a8

private theorem c1671 : v 69 → ¬v 70 → ¬v 199 → ¬v 72 → v 75 → ¬v 76 → ¬v 78 → ¬v 197 → ¬v 196 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  have b0 : v 67 := Classical.byContradiction fun u => c1670 h u a0 a1 a3 a4 a5 a6 a7 a8 a2
  have b1 : v 65 := Classical.byContradiction fun u => h.c1346 u b0 a1
  exact h.c1355 b1 b0 a1 a5 a7

private theorem c1672 : ¬v 70 → ¬v 72 → v 75 → ¬v 76 → ¬v 78 → ¬v 81 → ¬v 197 → ¬v 196 → ¬v 199 → ¬v 202 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  have b0 : v 69 := Classical.byContradiction fun u => h.c1413 u a0 a1 a5 a9
  exact c1671 h b0 a0 a8 a1 a2 a3 a4 a6 a7

private theorem c1673 : ¬v 72 → v 75 → ¬v 202 → ¬v 76 → ¬v 78 → ¬v 81 → ¬v 197 → ¬v 196 → ¬v 199 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  have b0 : v 70 := Classical.byContradiction fun u => c1672 h u a0 a1 a3 a4 a5 a6 a7 a8 a2
  have b1 : v 69 := Classical.byContradiction fun u => h.c1406 u b0 a0
  exact h.c1415 b1 b0 a0 a5 a2

private theorem c1674 : v 75 → ¬v 76 → ¬v 202 → ¬v 199 → ¬v 78 → ¬v 81 → ¬v 197 → ¬v 196 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  have b0 : v 72 := Classical.byContradiction fun u => c1673 h u a0 a2 a1 a4 a5 a6 a7 a3
  have b1 : v 66 := Classical.byContradiction fun u => h.c1374 u b0 a4
  have b2 : v 67 := Classical.byContradiction fun u => h.c1376 u b0 a4
  have b3 : v 69 := Classical.byContradiction fun u => h.c1410 u b0 a5
  have b4 : ¬v 65 := fun u => h.c1344 u b1 b3 a0 a7
  exact h.c1348 b4 b2 a1

private theorem c1675 : ¬v 76 → ¬v 78 → ¬v 81 → ¬v 197 → ¬v 196 → ¬v 199 → ¬v 202 → ¬v 206 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  have b0 : v 75 := Classical.byContradiction fun u => h.c1461 u a0 a1 a2 a7
  exact c1674 h b0 a0 a6 a5 a1 a2 a3 a4

private theorem c1676 : ¬v 78 → ¬v 81 → ¬v 206 → ¬v 197 → ¬v 196 → ¬v 199 → ¬v 202 → False := by
  intro a0 a1 a2 a3 a4 a5 a6
  have b0 : v 76 := Classical.byContradiction fun u => c1675 h u a0 a1 a3 a4 a5 a6 a2
  have b1 : v 75 := Classical.byContradiction fun u => h.c1454 u b0 a0
  exact h.c1463 b1 b0 a0 a1 a2

private theorem c1677 : v 67 → v 70 → v 69 → v 72 → v 76 → v 75 → v 78 → ¬v 197 → ¬v 196 → ¬v 199 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  have b0 : ¬v 65 := fun u => h.c1356 u a0 a1 a4 a7
  have b1 : ¬v 66 := fun u => h.c1380 u a0 a3 a6 a9
  exact h.c1342 b0 b1 a2 a5 a8

private theorem c1678 : v 70 → v 69 → ¬v 199 → v 72 → v 76 → v 75 → v 78 → ¬v 197 → ¬v 196 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  have b0 : ¬v 67 := fun u => c1677 h u a0 a1 a3 a4 a5 a6 a7 a8 a2
  have b1 : ¬v 65 := fun u => h.c1345 u b0 a0
  exact h.c1354 b1 b0 a0 a4 a7

private theorem c1679 : v 72 → v 78 → ¬v 81 → ¬v 197 → ¬v 196 → ¬v 199 → False := by
  intro a0 a1 a2 a3 a4 a5
  have b0 : v 76 := Classical.byContradiction fun u => h.c1460 u a1 a2
  have b1 : v 75 := Classical.byContradiction fun u => h.c1458 u a1 a2
  have b2 : v 69 := Classical.byContradiction fun u => h.c1410 u a0 a2
  have b3 : v 70 := Classical.byContradiction fun u => h.c1412 u a0 a2
  exact c1678 h b3 b2 a5 a0 b0 b1 a1 a3 a4

private theorem c1680 : ¬v 81 → ¬v 197 → ¬v 206 → ¬v 202 → ¬v 196 → ¬v 199 → False := by
  intro a0 a1 a2 a3 a4 a5
  have b0 : v 78 := Classical.byContradiction fun u => c1676 h u a0 a2 a1 a4 a5 a3
  have b1 : v 75 := Classical.byContradiction fun u => h.c1458 u b0 a0
  have b2 : v 76 := Classical.byContradiction fun u => h.c1460 u b0 a0
  have b3 : ¬v 72 := fun u => c1679 h u b0 a0 a1 a4 a5
  have b4 : ¬v 66 := fun u => h.c1373 u b3 b0
  have b5 : ¬v 67 := fun u => h.c1375 u b3 b0
  have b6 : ¬v 65 := fun u => h.c1335 u b4 b1
  have b7 : ¬v 69 := fun u => h.c1342 b6 b4 u b1 a4
  have b8 : ¬v 70 := fun u => h.c1354 b6 b5 u b2 a1
  exact h.c1413 b7 b8 b3 a0 a3

private theorem c1681 : ¬v 72 → ¬v 75 → v 76 → v 78 → v 81 → ¬v 196 → False := by
  intro a0 a1 a2 a3 a4 a5
  have b0 : ¬v 66 := fun u => h.c1373 u a0 a3
  have b1 : ¬v 67 := fun u => h.c1375 u a0 a3
  have b2 : ¬v 69 := fun u => h.c1409 u a0 a4
  have b3 : ¬v 65 := fun u => h.c1347 u b1 a2
  exact h.c1341 b3 b0 b2 a1 a5

private theorem c1682 : ¬v 67 → v 72 → v 78 → ¬v 199 → False := by
  intro a0 a1 a2 a3
  have b0 : ¬v 66 := fun u => h.c1369 u a0 a1
  exact h.c1378 b0 a0 a1 a2 a3

private theorem c1683 : ¬v 69 → ¬v 66 → v 67 → v 72 → ¬v 75 → v 76 → v 81 → ¬v 197 → ¬v 196 → ¬v 202 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  have b0 : v 70 := Classical.byContradiction fun u => h.c1414 a0 u a3 a6 a9
  have b1 : ¬v 65 := fun u => h.c1356 u a2 b0 a5 a7
  exact h.c1341 b1 a1 a0 a4 a8

private theorem c1684 : ¬v 66 → v 67 → ¬v 202 → v 72 → ¬v 75 → v 76 → v 81 → ¬v 197 → ¬v 196 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  have b0 : v 69 := Classical.byContradiction fun u => c1683 h u a0 a1 a3 a4 a5 a6 a7 a8 a2
  exact h.c1340 a0 b0 a4

private theorem c1685 : v 76 → v 78 → ¬v 197 → ¬v 196 → ¬v 199 → ¬v 202 → ¬v 206 → False := by
  intro a0 a1 a2 a3 a4 a5 a6
  have b0 : v 81 := Classical.byContradiction fun u => c1680 h u a2 a6 a5 a3 a4
  have b1 : ¬v 75 := fun u => h.c1464 u a0 a1 b0 a6
  have b2 : v 72 := Classical.byContradiction fun u => c1681 h u b1 a0 a1 b0 a3
  have b3 : v 67 := Classical.byContradiction fun u => c1682 h u b2 a1 a4
  have b4 : ¬v 66 := fun u => h.c1380 u b3 b2 a1 a4
  exact c1684 h b4 b3 a5 b2 b1 a0 b0 a2 a3

private theorem c1686 : v 78 → ¬v 197 → ¬v 196 → ¬v 199 → ¬v 202 → ¬v 206 → False := by
  intro a0 a1 a2 a3 a4 a5
  have b0 : v 81 := Classical.byContradiction fun u => c1680 h u a1 a5 a4 a2 a3
  have b1 : ¬v 76 := fun u => c1685 h u a0 a1 a2 a3 a4 a5
  have b2 : ¬v 75 := fun u => h.c1453 u b1 a0
  exact h.c1462 b2 b1 a0 b0 a5

private theorem c1687 : v 72 → ¬v 78 → v 81 → ¬v 197 → ¬v 196 → ¬v 202 → False := by
  intro a0 a1 a2 a3 a4 a5
  have b0 : ¬v 76 := fun u => h.c1459 u a1 a2
  have b1 : ¬v 75 := fun u => h.c1457 u a1 a2
  have b2 : v 66 := Classical.byContradiction fun u => h.c1374 u a0 a1
  have b3 : v 67 := Classical.byContradiction fun u => h.c1376 u a0 a1
  have b4 : v 65 := Classical.byContradiction fun u => h.c1336 u b2 b1
  have b5 : v 69 := Classical.byContradiction fun u => h.c1343 b4 b2 u b1 a4
  have b6 : v 70 := Classical.byContradiction fun u => h.c1355 b4 b3 u b0 a3
  exact h.c1416 b5 b6 a0 a2 a5

private theorem c1688 : v 67 → ¬v 72 → ¬v 78 → ¬v 199 → False := by
  intro a0 a1 a2 a3
  have b0 : v 66 := Classical.byContradiction fun u => h.c1370 u a0 a1
  exact h.c1379 b0 a0 a1 a2 a3

private theorem c1689 : ¬v 197 → ¬v 196 → ¬v 206 → ¬v 202 → ¬v 199 → False := by
  intro a0 a1 a2 a3 a4
  have b0 : v 81 := Classical.byContradiction fun u => c1680 h u a0 a2 a3 a1 a4
  have b1 : ¬v 78 := fun u => c1686 h u a0 a1 a4 a3 a2
  have b2 : ¬v 75 := fun u => h.c1457 u b1 b0
  have b3 : ¬v 76 := fun u => h.c1459 u b1 b0
  have b4 : ¬v 72 := fun u => c1687 h u b1 b0 a0 a1 a3
  have b5 : ¬v 69 := fun u => h.c1409 u b4 b0
  have b6 : ¬v 70 := fun u => h.c1411 u b4 b0
  have b7 : ¬v 67 := fun u => c1688 h u b4 b1 a4
  have b8 : v 66 := Classical.byContradiction fun u => h.c1377 u b7 b4 b1 a4
  have b9 : v 65 := Classical.byContradiction fun u => h.c1353 u b7 b6 b3 a0
  exact h.c1343 b9 b8 b5 b2 a1

private theorem c1691 : ¬v 72 → ¬v 78 → v 81 → ¬v 196 → ¬v 199 → False := by
  intro a0 a1 a2 a3 a4
  have b0 : ¬v 75 := fun u => h.c1457 u a1 a2
  have b1 : ¬v 69 := fun u => h.c1409 u a0 a2
  have b2 : ¬v 67 := fun u => c1688 h u a0 a1 a4
  have b3 : v 66 := Classical.byContradiction fun u => h.c1377 u b2 a0 a1 a4
  have b4 : v 65 := Classical.byContradiction fun u => h.c1336 u b3 b0
  exact h.c1343 b4 b3 b1 b0 a3

private theorem c1692 : ¬v 78 → v 81 → ¬v 196 → ¬v 199 → ¬v 202 → False := by
  intro a0 a1 a2 a3 a4
  have b0 : ¬v 75 := fun u => h.c1457 u a0 a1
  have b1 : v 72 := Classical.byContradiction fun u => c1691 h u a0 a1 a2 a3
  have b2 : v 66 := Classical.byContradiction fun u => h.c1374 u b1 a0
  have b3 : v 65 := Classical.byContradiction fun u => h.c1336 u b2 b0
  have b4 : v 69 := Classical.byContradiction fun u => h.c1343 b3 b2 u b0 a2
  have b5 : v 70 := Classical.byContradiction fun u => h.c1405 b4 u b1
  exact h.c1416 b4 b5 b1 a1 a4

private theorem c1693 : ¬v 75 → ¬v 66 → v 67 → v 78 → v 81 → v 197 → ¬v 196 → ¬v 206 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  have b0 : v 21 := Classical.byContradiction fun u => h.c1659 u
  have b1 : v 24 := Classical.byContradiction fun u => h.c1662 u
  have b2 : v 17 := Classical.byContradiction fun u => h.c1655 u
  have b3 : v 19 := Classical.byContradiction fun u => h.c1657 u
  have b4 : v 15 := Classical.byContradiction fun u => h.c1653 u
  have b5 : v 14 := Classical.byContradiction fun u => h.c1652 u
  have b6 : v 123 := Classical.byContradiction fun u => h.c468 b5 b2 b0 a2 u
  have b7 : v 76 := Classical.byContradiction fun u => h.c1462 a0 u a3 a4 a7
  have b8 : ¬v 69 := fun u => h.c1340 a1 u a0
  have b9 : v 132 := Classical.byContradiction fun u => h.c576 b3 b0 b1 b7 u
  have b10 : v 70 := Classical.byContradiction fun u => h.c1351 a2 u b7
  have b11 : v 65 := Classical.byContradiction fun u => h.c1341 u a1 b8 a0 a6
  have b12 : v 126 := Classical.byContradiction fun u => h.c504 b4 b2 b1 b10 u
  have b13 : v 121 := Classical.byContradiction fun u => h.c444 b5 b4 b3 b11 u
  exact h.c1569 b13 b6 b12 b9 a5

private theorem c1694 : v 75 → v 78 → v 81 → ¬v 206 → False := by
  intro a0 a1 a2 a3
  have b0 : v 76 := Classical.byContradiction fun u => h.c1453 a0 u a1
  exact h.c1464 a0 b0 a1 a2 a3

private theorem c1695 : v 81 → ¬v 196 → ¬v 199 → ¬v 202 → ¬v 206 → False := by
  intro a0 a1 a2 a3 a4
  have b0 : v 197 := Classical.byContradiction fun u => c1689 h u a1 a4 a3 a2
  have b1 : v 78 := Classical.byContradiction fun u => c1692 h u a0 a1 a2 a3
  have b2 : ¬v 75 := fun u => c1694 h u b1 a0 a4
  have b3 : v 76 := Classical.byContradiction fun u => h.c1462 b2 u b1 a0 a4
  have b4 : v 72 := Classical.byContradiction fun u => c1681 h u b2 b3 b1 a0 a1
  have b5 : v 67 := Classical.byContradiction fun u => c1682 h u b4 b1 a2
  have b6 : ¬v 66 := fun u => h.c1380 u b5 b4 b1 a2
  exact c1693 h b2 b6 b5 b1 a0 b0 a1 a4

private theorem c1696 : ¬v 69 → ¬v 81 → ¬v 202 → False := by
  intro a0 a1 a2
  have b0 : ¬v 70 := fun u => h.c1408 a0 u a1
  have b1 : ¬v 72 := fun u => h.c1410 a0 u a1
  exact h.c1413 a0 b0 b1 a1 a2

private theorem c1697 : ¬v 66 → v 75 → v 69 → ¬v 196 → False := by
  intro a0 a1 a2 a3
  have b0 : ¬v 65 := fun u => h.c1335 u a0 a1
  exact h.c1342 b0 a0 a2 a1 a3

private theorem c1698 : v 78 → v 69 → ¬v 81 → ¬v 196 → ¬v 199 → False := by
  intro a0 a1 a2 a3 a4
  have b0 : v 75 := Classical.byContradiction fun u => h.c1458 u a0 a2
  have b1 : v 66 := Classical.byContradiction fun u => c1697 h u b0 a1 a3
  have b2 : v 67 := Classical.byContradiction fun u => h.c1371 b1 u a0
  have b3 : v 72 := Classical.byContradiction fun u => h.c1373 b1 u a0
  exact h.c1380 b1 b2 b3 a0 a4

private theorem c1702 : ¬v 77 → ¬v 65 → ¬v 198 → False := by
  intro a0 a1 a2
  have b0 : ¬v 68 := fun u => h.c1360 a1 u a0
  have b1 : ¬v 71 := fun u => h.c1362 a1 u a0
  exact h.c1365 a1 b0 b1 a0 a2

private theorem c1709 : v 50 → v 52 → v 108 → v 56 → v 66 → False := by
  intro a0 a1 a2 a3 a4
  have b0 : v 16 := Classical.byContradiction fun u => h.c1654 u
  have b1 : v 11 := Classical.byContradiction fun u => h.c1649 u
  have b2 : v 20 := Classical.byContradiction fun u => h.c1658 u
  have b3 : v 14 := Classical.byContradiction fun u => h.c1652 u
  have b4 : v 9 := Classical.byContradiction fun u => h.c1647 u
  have b5 : v 8 := Classical.byContradiction fun u => h.c1646 u
  have b6 : v 112 := Classical.byContradiction fun u => h.c336 b4 b1 b2 a3 u
  have b7 : v 122 := Classical.byContradiction fun u => h.c456 b3 b0 b2 a4 u
  have b8 : v 106 := Classical.byContradiction fun u => h.c264 b5 b4 b3 a0 u
  have b9 : v 177 := Classical.byContradiction fun u => h.c1116 a0 a1 a3 a4 u
  exact h.c1549 b8 a2 b6 b7 b9

private theorem c1712 : ¬v 50 → ¬v 57 → v 187 → ¬v 60 → ¬v 55 → ¬v 70 → ¬v 67 → ¬v 65 → v 197 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  have b0 : ¬v 53 := fun u => h.c1120 a0 u a6
  have b1 : v 178 := Classical.byContradiction fun u => h.c1125 a0 b0 a1 a6 u
  have b2 : ¬v 51 := fun u => h.c1096 a0 u a7
  have b3 : v 176 := Classical.byContradiction fun u => h.c1101 a0 b2 a4 a7 u
  have b4 : v 181 := Classical.byContradiction fun u => h.c1161 b2 b0 a3 a5 u
  exact h.c1619 b3 b1 b4 a2 a8

private theorem c1713 : v 50 → v 66 → False := by
  intro a0 a1
  have b0 : v 8 := Classical.byContradiction fun u => h.c1646 u
  have b1 : v 11 := Classical.byContradiction fun u => h.c1649 u
  have b2 : v 16 := Classical.byContradiction fun u => h.c1654 u
  have b3 : v 52 := Classical.byContradiction fun u => h.c1107 a0 u a1
  have b4 : v 56 := Classical.byContradiction fun u => h.c1109 a0 u a1
  have b5 : v 108 := Classical.byContradiction fun u => h.c288 b0 b1 b2 b3 u
  exact c1709 h a0 b3 b5 b4 a1

private theorem c1714 : v 75 → v 66 → ¬v 78 → v 69 → ¬v 81 → v 197 → ¬v 196 → ¬v 206 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  have b0 : ¬v 50 := fun u => c1713 h u a1
  have b1 : ¬v 76 := fun u => h.c1463 a0 u a2 a4 a7
  have b2 : ¬v 65 := fun u => h.c1344 u a1 a3 a0 a6
  have b3 : ¬v 67 := fun u => h.c1348 b2 u b1
  have b4 : ¬v 70 := fun u => h.c1350 b2 u b1
  have b5 : ¬v 53 := fun u => h.c1120 b0 u b3
  have b6 : ¬v 57 := fun u => h.c1122 b0 u b3
  have b7 : ¬v 55 := fun u => h.c1098 b0 u b2
  have b8 : ¬v 60 := fun u => h.c1160 b5 u b4
  have b9 : ¬v 187 := fun u => c1712 h b0 b6 u b8 b7 b4 b3 b2 a5
  exact h.c1233 b7 b6 b8 b1 b9

private theorem c1715 : ¬v 75 → ¬v 78 → ¬v 81 → ¬v 206 → False := by
  intro a0 a1 a2 a3
  have b0 : ¬v 76 := fun u => h.c1454 a0 u a1
  exact h.c1461 a0 b0 a1 a2 a3

private theorem c1716 : ¬v 196 → ¬v 199 → ¬v 206 → ¬v 202 → False := by
  intro a0 a1 a2 a3
  have b0 : v 197 := Classical.byContradiction fun u => c1689 h u a0 a2 a3 a1
  have b1 : ¬v 81 := fun u => c1695 h u a0 a1 a3 a2
  have b2 : v 69 := Classical.byContradiction fun u => c1696 h u b1 a3
  have b3 : ¬v 78 := fun u => c1698 h u b2 b1 a0 a1
  have b4 : v 75 := Classical.byContradiction fun u => c1715 h u b3 b1 a2
  have b5 : v 66 := Classical.byContradiction fun u => c1697 h u b4 b2 a0
  exact c1714 h b4 b5 b3 b2 b1 b0 a0 a2

private theorem c1717 : ¬v 76 → v 197 → ¬v 65 → ¬v 50 → False := by
  intro a0 a1 a2 a3
  have b0 : ¬v 55 := fun u => h.c1098 a3 u a2
  have b1 : ¬v 67 := fun u => h.c1348 a2 u a0
  have b2 : ¬v 70 := fun u => h.c1350 a2 u a0
  have b3 : ¬v 57 := fun u => h.c1228 b0 u a0
  have b4 : ¬v 60 := fun u => h.c1230 b0 u a0
  have b5 : ¬v 187 := fun u => c1712 h a3 b3 u b4 b0 b2 b1 a2 a1
  exact h.c1233 b0 b3 b4 a0 b5

private theorem c1718 : ¬v 78 → v 76 → v 75 → ¬v 206 → False := by
  intro a0 a1 a2 a3
  have b0 : ¬v 81 := fun u => h.c1457 a2 a0 u
  exact h.c1463 a2 a1 a0 b0 a3

private theorem c1719 : v 78 → v 66 → ¬v 199 → False := by
  intro a0 a1 a2
  have b0 : v 67 := Classical.byContradiction fun u => h.c1371 a1 u a0
  have b1 : v 72 := Classical.byContradiction fun u => h.c1373 a1 u a0
  exact h.c1380 a1 b0 b1 a0 a2

private theorem c1720 : v 75 → v 125 → ¬v 78 → ¬v 50 → v 122 → v 196 → ¬v 206 → False := by
  intro a0 a1 a2 a3 a4 a5 a6
  have b0 : v 23 := Classical.byContradiction fun u => h.c1661 u
  have b1 : v 20 := Classical.byContradiction fun u => h.c1658 u
  have b2 : v 19 := Classical.byContradiction fun u => h.c1657 u
  have b3 : v 15 := Classical.byContradiction fun u => h.c1653 u
  have b4 : v 14 := Classical.byContradiction fun u => h.c1652 u
  have b5 : v 131 := Classical.byContradiction fun u => h.c564 b2 b1 b0 a0 u
  have b6 : ¬v 121 := fun u => h.c1568 u a4 a1 b5 a5
  have b7 : ¬v 65 := fun u => h.c444 b4 b3 b2 u b6
  have b8 : ¬v 76 := fun u => c1718 h a2 u a0 a6
  have b9 : ¬v 67 := fun u => h.c1348 b7 u b8
  have b10 : ¬v 70 := fun u => h.c1350 b7 u b8
  have b11 : ¬v 197 := fun u => c1717 h b8 u b7 a3
  exact h.c1353 b7 b9 b10 b8 b11

private theorem c1721 : v 69 → ¬v 78 → ¬v 50 → v 122 → v 196 → ¬v 202 → ¬v 206 → False := by
  intro a0 a1 a2 a3 a4 a5 a6
  have b0 : v 23 := Classical.byContradiction fun u => h.c1661 u
  have b1 : v 16 := Classical.byContradiction fun u => h.c1654 u
  have b2 : v 15 := Classical.byContradiction fun u => h.c1653 u
  have b3 : v 125 := Classical.byContradiction fun u => h.c492 b2 b1 b0 a0 u
  have b4 : ¬v 75 := fun u => c1720 h u b3 a1 a2 a3 a4 a6
  have b5 : v 81 := Classical.byContradiction fun u => c1715 h b4 a1 u a6
  have b6 : v 70 := Classical.byContradiction fun u => h.c1407 a0 u b5
  have b7 : v 72 := Classical.byContradiction fun u => h.c1409 a0 u b5
  exact h.c1416 a0 b6 b7 b5 a5

private theorem c1722 : v 56 → v 176 → v 55 → v 180 → ¬v 59 → ¬v 52 → ¬v 75 → v 66 → v 196 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  have b0 : ¬v 50 := fun u => c1713 h u a7
  have b1 : v 186 := Classical.byContradiction fun u => h.c1223 a2 a0 a4 a6 u
  have b2 : v 177 := Classical.byContradiction fun u => h.c1114 b0 a5 a0 a7 u
  exact h.c1618 a1 b2 a3 b1 a8

private theorem c1725 : ¬v 56 → v 191 → v 195 → ¬v 63 → ¬v 57 → ¬v 58 → ¬v 79 → ¬v 78 → v 209 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  have b0 : ¬v 62 := fun u => h.c1256 a4 u a7
  have b1 : v 189 := Classical.byContradiction fun u => h.c1257 a0 a4 b0 a7 u
  have b2 : v 190 := Classical.byContradiction fun u => h.c1269 a0 a5 a3 a6 u
  exact h.c1631 b1 b2 a1 a2 a8

private theorem c1726 : ¬v 57 → ¬v 58 → ¬v 79 → ¬v 73 → ¬v 71 → v 70 → v 81 → ¬v 69 → ¬v 78 → v 66 → v 196 → v 209 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
  have b0 : v 72 := Classical.byContradiction fun u => h.c1406 a7 a5 u
  have b1 : ¬v 74 := fun u => h.c1429 a5 a4 u
  have b2 : ¬v 84 := fun u => h.c1445 b0 b1 u
  have b3 : ¬v 75 := fun u => h.c1339 a9 a7 u
  have b4 : ¬v 76 := fun u => h.c1454 b3 u a8
  have b5 : v 67 := Classical.byContradiction fun u => h.c1352 u a5 b4
  have b6 : ¬v 80 := fun u => h.c1397 b5 b1 u
  have b7 : v 65 := Classical.byContradiction fun u => h.c1334 u a9 a7
  have b8 : ¬v 50 := fun u => c1713 h u a9
  have b9 : ¬v 53 := fun u => h.c1123 u a0 b5
  have b10 : ¬v 62 := fun u => h.c1256 a0 u a8
  have b11 : ¬v 51 := fun u => h.c1155 u b9 a5
  have b12 : ¬v 52 := fun u => h.c1179 u b9 b0
  have b13 : ¬v 59 := fun u => h.c1289 u b10 a6
  have b14 : v 180 := Classical.byContradiction fun u => h.c1149 b11 b12 b13 a7 u
  have b15 : ¬v 54 := fun u => h.c1168 b11 u a4
  have b16 : ¬v 64 := fun u => h.c1206 b9 u b1
  have b17 : ¬v 63 := fun u => h.c1196 b15 u a3
  have b18 : v 195 := Classical.byContradiction fun u => h.c1329 b10 b17 b16 b2 u
  have b19 : v 191 := Classical.byContradiction fun u => h.c1281 a0 a1 b16 b6 u
  have b20 : v 56 := Classical.byContradiction fun u => c1725 h u b19 b18 b17 a0 a1 a2 a8 a11
  have b21 : v 55 := Classical.byContradiction fun u => h.c1214 u b20 b13
  have b22 : ¬v 176 := fun u => c1722 h b20 u b21 b14 b13 b12 b3 a9 a10
  exact h.c1102 b8 b11 b21 b7 b22

private theorem c1727 : v 51 → v 70 → False := by
  intro a0 a1
  have b0 : v 15 := Classical.byContradiction fun u => h.c1653 u
  have b1 : v 17 := Classical.byContradiction fun u => h.c1655 u
  have b2 : v 8 := Classical.byContradiction fun u => h.c1646 u
  have b3 : v 24 := Classical.byContradiction fun u => h.c1662 u
  have b4 : v 12 := Classical.byContradiction fun u => h.c1650 u
  have b5 : v 10 := Classical.byContradiction fun u => h.c1648 u
  have b6 : v 126 := Classical.byContradiction fun u => h.c504 b0 b1 b3 a1 u
  have b7 : v 107 := Classical.byContradiction fun u => h.c276 b2 b5 b0 a0 u
  have b8 : v 53 := Classical.byContradiction fun u => h.c1155 a0 u a1
  have b9 : v 60 := Classical.byContradiction fun u => h.c1157 a0 u a1
  have b10 : v 109 := Classical.byContradiction fun u => h.c300 b2 b4 b1 b8 u
  have b11 : v 116 := Classical.byContradiction fun u => h.c384 b5 b4 b3 b9 u
  have b12 : v 181 := Classical.byContradiction fun u => h.c1164 a0 b8 b9 a1 u
  exact h.c1553 b7 b10 b11 b6 b12

private theorem c1728 : v 57 → v 180 → ¬v 59 → ¬v 52 → ¬v 51 → v 65 → ¬v 75 → ¬v 78 → v 66 → v 196 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  have b0 : ¬v 76 := fun u => h.c1454 a6 u a7
  have b1 : ¬v 50 := fun u => c1713 h u a8
  have b2 : v 55 := Classical.byContradiction fun u => h.c1228 u a0 b0
  have b3 : v 56 := Classical.byContradiction fun u => h.c1252 u a0 a7
  have b4 : v 176 := Classical.byContradiction fun u => h.c1102 b1 a4 b2 a5 u
  exact c1722 h b3 b4 b2 a1 a2 a3 a6 a8 a9

private theorem c1729 : ¬v 73 → ¬v 56 → v 70 → v 81 → ¬v 69 → ¬v 78 → v 66 → v 196 → v 209 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  have b0 : ¬v 75 := fun u => h.c1339 a6 a4 u
  have b1 : v 65 := Classical.byContradiction fun u => h.c1334 u a6 a4
  have b2 : ¬v 51 := fun u => c1727 h u a2
  have b3 : ¬v 52 := fun u => h.c1144 b2 u a4
  have b4 : ¬v 59 := fun u => h.c1146 b2 u a4
  have b5 : v 180 := Classical.byContradiction fun u => h.c1149 b2 b3 b4 a4 u
  have b6 : ¬v 57 := fun u => c1728 h u b5 b4 b3 b2 b1 b0 a5 a6 a7
  have b7 : ¬v 79 := fun u => h.c1385 a6 a0 u
  have b8 : ¬v 71 := fun u => h.c1418 a4 u a0
  have b9 : ¬v 58 := fun u => h.c1264 a1 u b7
  exact c1726 h b6 b9 b7 a0 b8 a2 a3 a4 a5 a6 a7 a8

private theorem c1730 : v 84 → v 129 → v 72 → v 205 → False := by
  intro a0 a1 a2 a3
  have b0 : v 16 := Classical.byContradiction fun u => h.c1654 u
  have b1 : v 27 := Classical.byContradiction fun u => h.c1665 u
  have b2 : v 26 := Classical.byContradiction fun u => h.c1664 u
  have b3 : v 28 := Classical.byContradiction fun u => h.c1666 u
  have b4 : v 18 := Classical.byContradiction fun u => h.c1656 u
  have b5 : v 17 := Classical.byContradiction fun u => h.c1655 u
  have b6 : v 128 := Classical.byContradiction fun u => h.c528 b0 b5 b2 a2 u
  have b7 : v 140 := Classical.byContradiction fun u => h.c672 b2 b1 b3 a0 u
  have b8 : v 74 := Classical.byContradiction fun u => h.c1445 a2 u a0
  have b9 : ¬v 130 := fun u => h.c1577 b6 a1 u b7 a3
  exact h.c552 b5 b4 b3 b8 b9

private theorem c1731 : ¬v 64 → ¬v 84 → ¬v 79 → ¬v 56 → ¬v 57 → ¬v 78 → v 209 → False := by
  intro a0 a1 a2 a3 a4 a5 a6
  have b0 : ¬v 80 := fun u => h.c1494 a5 u a1
  have b1 : ¬v 63 := fun u => h.c1266 a3 u a2
  have b2 : ¬v 58 := fun u => h.c1264 a3 u a2
  have b3 : ¬v 62 := fun u => h.c1256 a4 u a5
  have b4 : v 195 := Classical.byContradiction fun u => h.c1329 b3 b1 a0 a1 u
  have b5 : v 191 := Classical.byContradiction fun u => h.c1281 a4 b2 a0 b0 u
  exact c1725 h a3 b5 b4 b1 a4 b2 a2 a5 a6

private theorem c1732 : ¬v 56 → v 70 → v 81 → ¬v 69 → ¬v 78 → v 66 → v 196 → v 200 → v 205 → v 209 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  have b0 : v 16 := Classical.byContradiction fun u => h.c1654 u
  have b1 : v 18 := Classical.byContradiction fun u => h.c1656 u
  have b2 : v 14 := Classical.byContradiction fun u => h.c1652 u
  have b3 : v 27 := Classical.byContradiction fun u => h.c1665 u
  have b4 : v 22 := Classical.byContradiction fun u => h.c1660 u
  have b5 : v 20 := Classical.byContradiction fun u => h.c1658 u
  have b6 : ¬v 75 := fun u => h.c1339 a5 a3 u
  have b7 : v 65 := Classical.byContradiction fun u => h.c1334 u a5 a3
  have b8 : ¬v 51 := fun u => c1727 h u a1
  have b9 : ¬v 52 := fun u => h.c1144 b8 u a3
  have b10 : ¬v 59 := fun u => h.c1146 b8 u a3
  have b11 : v 180 := Classical.byContradiction fun u => h.c1149 b8 b9 b10 a3 u
  have b12 : ¬v 57 := fun u => c1728 h u b11 b10 b9 b8 b7 b6 a4 a5 a6
  have b13 : ¬v 62 := fun u => h.c1256 b12 u a4
  have b14 : v 72 := Classical.byContradiction fun u => h.c1406 a3 a1 u
  have b15 : v 122 := Classical.byContradiction fun u => h.c456 b2 b0 b5 a5 u
  have b16 : v 73 := Classical.byContradiction fun u => c1729 h u a0 a1 a2 a3 a4 a5 a6 a9
  have b17 : v 129 := Classical.byContradiction fun u => h.c540 b0 b1 b3 b16 u
  have b18 : v 68 := Classical.byContradiction fun u => h.c1381 a5 u b16
  have b19 : v 124 := Classical.byContradiction fun u => h.c480 b2 b1 b4 b18 u
  have b20 : ¬v 135 := fun u => h.c1572 b15 b19 b17 u a7
  have b21 : ¬v 79 := fun u => h.c612 b5 b4 b3 u b20
  have b22 : ¬v 84 := fun u => c1730 h u b17 b14 a8
  have b23 : v 64 := Classical.byContradiction fun u => c1731 h u b22 b21 a0 b12 a4 a9
  exact h.c1326 b13 b23 b22

private theorem c1733 : v 70 → v 81 → ¬v 69 → ¬v 78 → v 66 → v 196 → v 200 → v 205 → v 209 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  have b0 : v 65 := Classical.byContradiction fun u => h.c1334 u a4 a2
  have b1 : ¬v 75 := fun u => h.c1339 a4 a2 u
  have b2 : ¬v 50 := fun u => c1713 h u a4
  have b3 : ¬v 51 := fun u => c1727 h u a0
  have b4 : ¬v 52 := fun u => h.c1144 b3 u a2
  have b5 : ¬v 59 := fun u => h.c1146 b3 u a2
  have b6 : v 180 := Classical.byContradiction fun u => h.c1149 b3 b4 b5 a2 u
  have b7 : v 56 := Classical.byContradiction fun u => c1732 h u a0 a1 a2 a3 a4 a5 a6 a7 a8
  have b8 : v 55 := Classical.byContradiction fun u => h.c1214 u b7 b5
  have b9 : ¬v 176 := fun u => c1722 h b7 u b8 b6 b5 b4 b1 a4 a5
  exact h.c1102 b2 b3 b8 b0 b9

private theorem c1734 : v 64 → ¬v 60 → ¬v 62 → v 81 → v 210 → False := by
  intro a0 a1 a2 a3 a4
  have b0 : v 24 := Classical.byContradiction fun u => h.c1662 u
  have b1 : v 28 := Classical.byContradiction fun u => h.c1666 u
  have b2 : v 26 := Classical.byContradiction fun u => h.c1664 u
  have b3 : v 27 := Classical.byContradiction fun u => h.c1665 u
  have b4 : v 25 := Classical.byContradiction fun u => h.c1663 u
  have b5 : v 23 := Classical.byContradiction fun u => h.c1661 u
  have b6 : v 137 := Classical.byContradiction fun u => h.c636 b5 b0 b2 a3 u
  have b7 : v 83 := Classical.byContradiction fun u => h.c1314 a1 a0 u
  have b8 : v 84 := Classical.byContradiction fun u => h.c1326 a2 a0 u
  have b9 : v 139 := Classical.byContradiction fun u => h.c660 b0 b4 b1 b7 u
  have b10 : v 82 := Classical.byContradiction fun u => h.c1501 a3 u b7
  have b11 : v 140 := Classical.byContradiction fun u => h.c672 b2 b3 b1 b8 u
  have b12 : v 138 := Classical.byContradiction fun u => h.c648 b5 b4 b3 b10 u
  exact h.c1582 b6 b12 b9 b11 a4

private theorem c1735 : v 84 → v 81 → v 210 → False := by
  intro a0 a1 a2
  have b0 : v 26 := Classical.byContradiction fun u => h.c1664 u
  have b1 : v 27 := Classical.byContradiction fun u => h.c1665 u
  have b2 : v 23 := Classical.byContradiction fun u => h.c1661 u
  have b3 : v 28 := Classical.byContradiction fun u => h.c1666 u
  have b4 : v 25 := Classical.byContradiction fun u => h.c1663 u
  have b5 : v 24 := Classical.byContradiction fun u => h.c1662 u
  have b6 : v 137 := Classical.byContradiction fun u => h.c636 b2 b5 b0 a1 u
  have b7 : v 140 := Classical.byContradiction fun u => h.c672 b0 b1 b3 a0 u
  have b8 : v 82 := Classical.byContradiction fun u => h.c1503 a1 u a0
  have b9 : v 83 := Classical.byContradiction fun u => h.c1505 a1 u a0
  have b10 : v 138 := Classical.byContradiction fun u => h.c648 b2 b4 b1 b8 u
  have b11 : v 139 := Classical.byContradiction fun u => h.c660 b5 b4 b3 b9 u
  exact h.c1582 b6 b10 b11 b7 a2

private theorem c1736 : ¬v 52 → ¬v 73 → v 185 → v 195 → ¬v 63 → ¬v 54 → ¬v 53 → ¬v 72 → v 205 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  have b0 : ¬v 62 := fun u => h.c1184 a6 u a7
  have b1 : v 183 := Classical.byContradiction fun u => h.c1185 a0 a6 b0 a7 u
  have b2 : v 184 := Classical.byContradiction fun u => h.c1197 a0 a5 a4 a1 u
  exact h.c1627 b1 b2 a2 a3 a8

private theorem c1737 : v 66 → v 200 → v 201 → ¬v 202 → v 205 → ¬v 206 → v 209 → v 210 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  have b0 : v 20 := Classical.byContradiction fun u => h.c1658 u
  have b1 : v 16 := Classical.byContradiction fun u => h.c1654 u
  have b2 : v 14 := Classical.byContradiction fun u => h.c1652 u
  have b3 : ¬v 199 := fun u => h.c1636 u a1 a2 a4 a6
  have b4 : v 196 := Classical.byContradiction fun u => c1716 h u b3 a5 a3
  have b5 : v 122 := Classical.byContradiction fun u => h.c456 b2 b1 b0 a0 u
  have b6 : ¬v 50 := fun u => c1713 h u a0
  have b7 : ¬v 78 := fun u => c1719 h u a0 b3
  have b8 : ¬v 69 := fun u => c1721 h u b7 b6 b5 b4 a3 a5
  have b9 : v 81 := Classical.byContradiction fun u => c1696 h b8 u a3
  have b10 : ¬v 70 := fun u => c1733 h u b9 b8 b7 a0 b4 a1 a4 a6
  have b11 : ¬v 72 := fun u => h.c1414 b8 b10 u b9 a3
  have b12 : ¬v 67 := fun u => c1688 h u b11 b7 b3
  have b13 : ¬v 53 := fun u => h.c1120 b6 u b12
  have b14 : ¬v 57 := fun u => h.c1122 b6 u b12
  have b15 : ¬v 62 := fun u => h.c1184 b13 u b11
  have b16 : ¬v 60 := fun u => h.c1160 b13 u b10
  have b17 : v 178 := Classical.byContradiction fun u => h.c1125 b6 b13 b14 b12 u
  have b18 : ¬v 64 := fun u => c1734 h u b16 b15 b9 a7
  have b19 : ¬v 54 := fun u => h.c1202 b13 u b18
  have b20 : ¬v 58 := fun u => h.c1274 b14 u b18
  have b21 : ¬v 84 := fun u => c1735 h u b9 a7
  have b22 : ¬v 80 := fun u => h.c1494 b7 u b21
  have b23 : ¬v 74 := fun u => h.c1446 b11 u b21
  have b24 : v 191 := Classical.byContradiction fun u => h.c1281 b14 b20 b18 b22 u
  have b25 : v 185 := Classical.byContradiction fun u => h.c1209 b13 b19 b18 b23 u
  have b26 : ¬v 179 := fun u => h.c1623 b17 u b25 b24 a2
  have b27 : ¬v 68 := fun u => h.c1396 b12 u b22
  exact h.c1137 b6 b19 b20 b27 b26

private theorem c1738 : v 52 → v 186 → ¬v 55 → ¬v 59 → ¬v 56 → ¬v 65 → ¬v 69 → ¬v 66 → v 196 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  have b0 : v 50 := Classical.byContradiction fun u => h.c1106 u a0 a4
  have b1 : v 51 := Classical.byContradiction fun u => h.c1142 u a0 a3
  have b2 : v 177 := Classical.byContradiction fun u => h.c1115 b0 a0 a4 a7 u
  have b3 : v 180 := Classical.byContradiction fun u => h.c1151 b1 a0 a3 a6 u
  have b4 : v 176 := Classical.byContradiction fun u => h.c1103 b0 b1 a2 a5 u
  exact h.c1618 b4 b2 b3 a1 a8

private theorem c1739 : ¬v 62 → ¬v 65 → v 76 → ¬v 75 → v 78 → ¬v 72 → ¬v 84 → v 81 → ¬v 69 → ¬v 66 → v 196 → v 205 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
  have b0 : ¬v 74 := fun u => h.c1446 a5 u a6
  have b1 : ¬v 73 := fun u => h.c1444 a5 u a6
  have b2 : ¬v 56 := fun u => h.c1253 u a0 a4
  have b3 : ¬v 57 := fun u => h.c1255 u a0 a4
  have b4 : ¬v 59 := fun u => h.c1289 u a0 a7
  have b5 : ¬v 63 := fun u => h.c1324 a0 u a6
  have b6 : ¬v 64 := fun u => h.c1326 a0 u a6
  have b7 : ¬v 55 := fun u => h.c1227 u b3 a2
  have b8 : v 195 := Classical.byContradiction fun u => h.c1329 a0 b5 b6 a6 u
  have b9 : v 186 := Classical.byContradiction fun u => h.c1221 b7 b2 b4 a3 u
  have b10 : ¬v 52 := fun u => c1738 h u b9 b7 b4 b2 a1 a8 a9 a10
  have b11 : ¬v 53 := fun u => h.c1180 b10 u a5
  have b12 : v 183 := Classical.byContradiction fun u => h.c1185 b10 b11 a0 a5 u
  have b13 : ¬v 54 := fun u => h.c1192 b10 u b1
  have b14 : v 184 := Classical.byContradiction fun u => h.c1197 b10 b13 b5 b1 u
  have b15 : v 185 := Classical.byContradiction fun u => h.c1209 b11 b13 b6 b0 u
  exact h.c1627 b12 b14 b15 b8 a11

private theorem c1741 : ¬v 55 → v 52 → ¬v 65 → ¬v 75 → ¬v 69 → ¬v 66 → v 196 → False := by
  intro a0 a1 a2 a3 a4 a5 a6
  have b0 : ¬v 56 := fun u => h.c1216 a0 u a3
  have b1 : ¬v 59 := fun u => h.c1218 a0 u a3
  have b2 : v 186 := Classical.byContradiction fun u => h.c1221 a0 b0 b1 a3 u
  exact c1738 h a1 b2 a0 b1 b0 a2 a4 a5 a6

private theorem c1742 : ¬v 70 → ¬v 84 → ¬v 69 → ¬v 66 → ¬v 199 → ¬v 202 → v 205 → ¬v 206 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  have b0 : v 19 := Classical.byContradiction fun u => h.c1657 u
  have b1 : v 21 := Classical.byContradiction fun u => h.c1659 u
  have b2 : v 9 := Classical.byContradiction fun u => h.c1647 u
  have b3 : v 24 := Classical.byContradiction fun u => h.c1662 u
  have b4 : v 12 := Classical.byContradiction fun u => h.c1650 u
  have b5 : v 10 := Classical.byContradiction fun u => h.c1648 u
  have b6 : v 81 := Classical.byContradiction fun u => c1696 h a2 u a5
  have b7 : v 196 := Classical.byContradiction fun u => c1716 h u a4 a7 a5
  have b8 : ¬v 72 := fun u => h.c1414 a2 a0 u b6 a5
  have b9 : ¬v 67 := fun u => h.c1370 a3 u b8
  have b10 : v 78 := Classical.byContradiction fun u => h.c1377 a3 b9 b8 u a4
  have b11 : ¬v 75 := fun u => c1694 h u b10 b6 a7
  have b12 : v 76 := Classical.byContradiction fun u => h.c1462 b11 u b10 b6 a7
  have b13 : v 132 := Classical.byContradiction fun u => h.c576 b0 b1 b3 b12 u
  have b14 : ¬v 65 := fun u => h.c1349 u a0 b12
  have b15 : v 62 := Classical.byContradiction fun u => c1739 h u b14 b12 b11 b10 b8 a1 b6 a2 a3 b7 a6
  have b16 : v 52 := Classical.byContradiction fun u => h.c1182 u b15 b8
  have b17 : v 55 := Classical.byContradiction fun u => c1741 h u b16 b14 b11 a2 a3 b7
  have b18 : v 57 := Classical.byContradiction fun u => h.c1227 b17 u b12
  have b19 : v 60 := Classical.byContradiction fun u => h.c1229 b17 u b12
  have b20 : v 111 := Classical.byContradiction fun u => h.c324 b2 b5 b0 b17 u
  have b21 : v 113 := Classical.byContradiction fun u => h.c348 b2 b4 b1 b18 u
  have b22 : v 116 := Classical.byContradiction fun u => h.c384 b5 b4 b3 b19 u
  have b23 : v 187 := Classical.byContradiction fun u => h.c1236 b17 b18 b19 b12 u
  exact h.c1559 b20 b21 b22 b13 b23

private theorem c1743 : v 65 → v 76 → v 67 → v 70 → False := by
  intro a0 a1 a2 a3
  have b0 : v 17 := Classical.byContradiction fun u => h.c1655 u
  have b1 : v 21 := Classical.byContradiction fun u => h.c1659 u
  have b2 : v 24 := Classical.byContradiction fun u => h.c1662 u
  have b3 : v 19 := Classical.byContradiction fun u => h.c1657 u
  have b4 : v 15 := Classical.byContradiction fun u => h.c1653 u
  have b5 : v 14 := Classical.byContradiction fun u => h.c1652 u
  have b6 : v 132 := Classical.byContradiction fun u => h.c576 b3 b1 b2 a1 u
  have b7 : v 123 := Classical.byContradiction fun u => h.c468 b5 b0 b1 a2 u
  have b8 : v 126 := Classical.byContradiction fun u => h.c504 b4 b0 b2 a3 u
  have b9 : v 121 := Classical.byContradiction fun u => h.c444 b5 b4 b3 a0 u
  have b10 : v 197 := Classical.byContradiction fun u => h.c1356 a0 a2 a3 a1 u
  exact h.c1569 b9 b7 b8 b6 b10

private theorem c1744 : ¬v 50 → v 186 → ¬v 65 → v 180 → ¬v 52 → ¬v 51 → ¬v 66 → v 196 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  have b0 : ¬v 55 := fun u => h.c1100 a5 u a2
  have b1 : ¬v 56 := fun u => h.c1112 a4 u a6
  have b2 : v 177 := Classical.byContradiction fun u => h.c1113 a0 a4 b1 a6 u
  have b3 : v 176 := Classical.byContradiction fun u => h.c1101 a0 a5 b0 a2 u
  exact h.c1618 b3 b2 a3 a1 a7

private theorem c1745 : ¬v 69 → ¬v 66 → ¬v 199 → ¬v 202 → v 205 → ¬v 206 → v 210 → False := by
  intro a0 a1 a2 a3 a4 a5 a6
  have b0 : v 14 := Classical.byContradiction fun u => h.c1652 u
  have b1 : v 17 := Classical.byContradiction fun u => h.c1655 u
  have b2 : v 8 := Classical.byContradiction fun u => h.c1646 u
  have b3 : v 21 := Classical.byContradiction fun u => h.c1659 u
  have b4 : v 12 := Classical.byContradiction fun u => h.c1650 u
  have b5 : v 9 := Classical.byContradiction fun u => h.c1647 u
  have b6 : v 196 := Classical.byContradiction fun u => c1716 h u a2 a5 a3
  have b7 : v 81 := Classical.byContradiction fun u => c1696 h a0 u a3
  have b8 : ¬v 84 := fun u => c1735 h u b7 a6
  have b9 : v 70 := Classical.byContradiction fun u => c1742 h u b8 a0 a1 a2 a3 a4 a5
  have b10 : v 72 := Classical.byContradiction fun u => h.c1406 a0 b9 u
  have b11 : ¬v 51 := fun u => c1727 h u b9
  have b12 : v 78 := Classical.byContradiction fun u => h.c1374 a1 b10 u
  have b13 : v 67 := Classical.byContradiction fun u => c1682 h u b10 b12 a2
  have b14 : ¬v 52 := fun u => h.c1144 b11 u a0
  have b15 : ¬v 59 := fun u => h.c1146 b11 u a0
  have b16 : v 180 := Classical.byContradiction fun u => h.c1149 b11 b14 b15 a0 u
  have b17 : ¬v 75 := fun u => c1694 h u b12 b7 a5
  have b18 : v 123 := Classical.byContradiction fun u => h.c468 b0 b1 b3 b13 u
  have b19 : ¬v 56 := fun u => h.c1112 b14 u a1
  have b20 : v 76 := Classical.byContradiction fun u => h.c1462 b17 u b12 b7 a5
  have b21 : ¬v 65 := fun u => c1743 h u b20 b13 b9
  have b22 : ¬v 55 := fun u => h.c1100 b11 u b21
  have b23 : v 186 := Classical.byContradiction fun u => h.c1221 b22 b19 b15 b17 u
  have b24 : v 50 := Classical.byContradiction fun u => c1744 h u b23 b21 b16 b14 b11 a1 b6
  have b25 : v 106 := Classical.byContradiction fun u => h.c264 b2 b5 b0 b24 u
  have b26 : v 53 := Classical.byContradiction fun u => h.c1119 b24 u b13
  have b27 : v 57 := Classical.byContradiction fun u => h.c1121 b24 u b13
  have b28 : v 109 := Classical.byContradiction fun u => h.c300 b2 b4 b1 b26 u
  have b29 : v 178 := Classical.byContradiction fun u => h.c1128 b24 b26 b27 b13 u
  have b30 : v 113 := Classical.byContradiction fun u => h.c348 b5 b4 b3 b27 u
  exact h.c1550 b25 b28 b30 b18 b29

private theorem c1746 : ¬v 84 → ¬v 59 → ¬v 81 → v 210 → False := by
  intro a0 a1 a2 a3
  have b0 : ¬v 60 := fun u => h.c1288 a1 u a2
  have b1 : ¬v 62 := fun u => h.c1290 a1 u a2
  have b2 : v 192 := Classical.byContradiction fun u => h.c1293 a1 b0 b1 a2 u
  have b3 : ¬v 82 := fun u => h.c1504 a2 u a0
  have b4 : ¬v 83 := fun u => h.c1506 a2 u a0
  have b5 : ¬v 63 := fun u => h.c1324 b1 u a0
  have b6 : ¬v 64 := fun u => h.c1326 b1 u a0
  have b7 : ¬v 61 := fun u => h.c1300 a1 u b3
  have b8 : v 193 := Classical.byContradiction fun u => h.c1305 a1 b7 b5 b3 u
  have b9 : v 194 := Classical.byContradiction fun u => h.c1317 b0 b7 b6 b4 u
  have b10 : v 195 := Classical.byContradiction fun u => h.c1329 b1 b5 b6 a0 u
  exact h.c1632 b2 b8 b9 b10 a3

private theorem c1747 : v 84 → v 72 → v 205 → False := by
  intro a0 a1 a2
  have b0 : v 27 := Classical.byContradiction fun u => h.c1665 u
  have b1 : v 18 := Classical.byContradiction fun u => h.c1656 u
  have b2 : v 16 := Classical.byContradiction fun u => h.c1654 u
  have b3 : v 73 := Classical.byContradiction fun u => h.c1443 a1 u a0
  have b4 : ¬v 129 := fun u => c1730 h a0 u a1 a2
  exact h.c540 b2 b1 b0 b3 b4

private theorem c1748 : v 50 → v 67 → False := by
  intro a0 a1
  have b0 : v 14 := Classical.byContradiction fun u => h.c1652 u
  have b1 : v 17 := Classical.byContradiction fun u => h.c1655 u
  have b2 : v 8 := Classical.byContradiction fun u => h.c1646 u
  have b3 : v 21 := Classical.byContradiction fun u => h.c1659 u
  have b4 : v 12 := Classical.byContradiction fun u => h.c1650 u
  have b5 : v 9 := Classical.byContradiction fun u => h.c1647 u
  have b6 : v 123 := Classical.byContradiction fun u => h.c468 b0 b1 b3 a1 u
  have b7 : v 106 := Classical.byContradiction fun u => h.c264 b2 b5 b0 a0 u
  have b8 : v 53 := Classical.byContradiction fun u => h.c1119 a0 u a1
  have b9 : v 57 := Classical.byContradiction fun u => h.c1121 a0 u a1
  have b10 : v 109 := Classical.byContradiction fun u => h.c300 b2 b4 b1 b8 u
  have b11 : v 178 := Classical.byContradiction fun u => h.c1128 a0 b8 b9 a1 u
  have b12 : v 113 := Classical.byContradiction fun u => h.c348 b5 b4 b3 b9 u
  exact h.c1550 b7 b10 b12 b6 b11

private theorem c1749 : v 70 → ¬v 66 → ¬v 199 → ¬v 202 → v 205 → ¬v 206 → v 210 → False := by
  intro a0 a1 a2 a3 a4 a5 a6
  have b0 : v 69 := Classical.byContradiction fun u => c1745 h u a1 a2 a3 a4 a5 a6
  have b1 : ¬v 65 := fun u => h.c1333 u a1 b0
  have b2 : v 75 := Classical.byContradiction fun u => h.c1340 a1 b0 u
  have b3 : v 196 := Classical.byContradiction fun u => c1716 h u a2 a5 a3
  have b4 : ¬v 51 := fun u => c1727 h u a0
  have b5 : v 76 := Classical.byContradiction fun u => h.c1350 b1 a0 u
  have b6 : ¬v 55 := fun u => h.c1100 b4 u b1
  have b7 : v 78 := Classical.byContradiction fun u => c1718 h u b5 b2 a5
  have b8 : ¬v 81 := fun u => c1694 h b2 b7 u a5
  have b9 : v 72 := Classical.byContradiction fun u => h.c1415 b0 a0 u b8 a3
  have b10 : v 67 := Classical.byContradiction fun u => c1682 h u b9 b7 a2
  have b11 : ¬v 84 := fun u => c1747 h u b9 a4
  have b12 : v 59 := Classical.byContradiction fun u => c1746 h b11 u b8 a6
  have b13 : ¬v 50 := fun u => c1748 h u b10
  have b14 : ¬v 52 := fun u => h.c1108 b13 u a1
  have b15 : ¬v 56 := fun u => h.c1110 b13 u a1
  have b16 : v 177 := Classical.byContradiction fun u => h.c1113 b13 b14 b15 a1 u
  have b17 : v 176 := Classical.byContradiction fun u => h.c1101 b13 b4 b6 b1 u
  have b18 : v 180 := Classical.byContradiction fun u => h.c1150 b4 b14 b12 b0 u
  have b19 : v 186 := Classical.byContradiction fun u => h.c1222 b6 b15 b12 b2 u
  exact h.c1618 b17 b16 b18 b19 b3

private theorem c1750 : v 84 → v 78 → v 209 → False := by
  intro a0 a1 a2
  have b0 : v 26 := Classical.byContradiction fun u => h.c1664 u
  have b1 : v 27 := Classical.byContradiction fun u => h.c1665 u
  have b2 : v 20 := Classical.byContradiction fun u => h.c1658 u
  have b3 : v 28 := Classical.byContradiction fun u => h.c1666 u
  have b4 : v 22 := Classical.byContradiction fun u => h.c1660 u
  have b5 : v 21 := Classical.byContradiction fun u => h.c1659 u
  have b6 : v 134 := Classical.byContradiction fun u => h.c600 b2 b5 b0 a1 u
  have b7 : v 140 := Classical.byContradiction fun u => h.c672 b0 b1 b3 a0 u
  have b8 : v 79 := Classical.byContradiction fun u => h.c1491 a1 u a0
  have b9 : v 80 := Classical.byContradiction fun u => h.c1493 a1 u a0
  have b10 : v 135 := Classical.byContradiction fun u => h.c612 b2 b4 b1 b8 u
  have b11 : v 136 := Classical.byContradiction fun u => h.c624 b5 b4 b3 b9 u
  exact h.c1581 b6 b10 b11 b7 a2

private theorem c1752 : ¬v 51 → ¬v 83 → ¬v 84 → ¬v 72 → ¬v 70 → v 204 → False := by
  intro a0 a1 a2 a3 a4 a5
  have b0 : ¬v 71 := fun u => h.c1432 a4 u a1
  have b1 : ¬v 74 := fun u => h.c1446 a3 u a2
  have b2 : ¬v 53 := fun u => h.c1156 a0 u a4
  have b3 : ¬v 60 := fun u => h.c1158 a0 u a4
  have b4 : ¬v 62 := fun u => h.c1184 b2 u a3
  have b5 : v 181 := Classical.byContradiction fun u => h.c1161 a0 b2 b3 a4 u
  have b6 : ¬v 64 := fun u => h.c1326 b4 u a2
  have b7 : ¬v 61 := fun u => h.c1312 b3 u a1
  have b8 : v 194 := Classical.byContradiction fun u => h.c1317 b3 b7 b6 a1 u
  have b9 : ¬v 54 := fun u => h.c1204 b2 u b1
  have b10 : v 185 := Classical.byContradiction fun u => h.c1209 b2 b9 b6 b1 u
  have b11 : v 182 := Classical.byContradiction fun u => h.c1173 a0 b9 b7 b0 u
  exact h.c1626 b5 b11 b10 b8 a5

private theorem c1753 : v 200 → v 201 → ¬v 202 → v 204 → v 205 → ¬v 206 → v 209 → v 210 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  have b0 : v 23 := Classical.byContradiction fun u => h.c1661 u
  have b1 : v 15 := Classical.byContradiction fun u => h.c1653 u
  have b2 : v 10 := Classical.byContradiction fun u => h.c1648 u
  have b3 : v 16 := Classical.byContradiction fun u => h.c1654 u
  have b4 : v 11 := Classical.byContradiction fun u => h.c1649 u
  have b5 : v 8 := Classical.byContradiction fun u => h.c1646 u
  have b6 : ¬v 199 := fun u => h.c1636 u a0 a1 a4 a6
  have b7 : ¬v 66 := fun u => c1737 h u a0 a1 a2 a4 a5 a6 a7
  have b8 : v 69 := Classical.byContradiction fun u => c1745 h u b7 b6 a2 a4 a5 a7
  have b9 : v 125 := Classical.byContradiction fun u => h.c492 b1 b3 b0 b8 u
  have b10 : ¬v 65 := fun u => h.c1333 u b7 b8
  have b11 : ¬v 70 := fun u => c1749 h u b7 b6 a2 a4 a5 a7
  have b12 : ¬v 72 := fun u => h.c1405 b8 b11 u
  have b13 : ¬v 81 := fun u => h.c1407 b8 b11 u
  have b14 : ¬v 67 := fun u => h.c1346 b10 u b11
  have b15 : v 78 := Classical.byContradiction fun u => h.c1377 b7 b14 b12 u b6
  have b16 : ¬v 84 := fun u => c1750 h u b15 a6
  have b17 : ¬v 83 := fun u => h.c1506 b13 u b16
  have b18 : v 59 := Classical.byContradiction fun u => c1746 h b16 u b13 a7
  have b19 : v 115 := Classical.byContradiction fun u => h.c372 b2 b4 b0 b18 u
  have b20 : v 51 := Classical.byContradiction fun u => c1752 h u b17 b16 b12 b11 a3
  have b21 : v 107 := Classical.byContradiction fun u => h.c276 b5 b2 b1 b20 u
  have b22 : v 52 := Classical.byContradiction fun u => h.c1143 b20 u b8
  have b23 : v 108 := Classical.byContradiction fun u => h.c288 b5 b4 b3 b22 u
  have b24 : v 180 := Classical.byContradiction fun u => h.c1152 b20 b22 b18 b8 u
  exact h.c1552 b21 b23 b19 b9 b24

private theorem c1754 : v 69 → v 51 → False := by
  intro a0 a1
  have b0 : v 15 := Classical.byContradiction fun u => h.c1653 u
  have b1 : v 16 := Classical.byContradiction fun u => h.c1654 u
  have b2 : v 8 := Classical.byContradiction fun u => h.c1646 u
  have b3 : v 23 := Classical.byContradiction fun u => h.c1661 u
  have b4 : v 11 := Classical.byContradiction fun u => h.c1649 u
  have b5 : v 10 := Classical.byContradiction fun u => h.c1648 u
  have b6 : v 107 := Classical.byContradiction fun u => h.c276 b2 b5 b0 a1 u
  have b7 : v 125 := Classical.byContradiction fun u => h.c492 b0 b1 b3 a0 u
  have b8 : v 52 := Classical.byContradiction fun u => h.c1143 a1 u a0
  have b9 : v 59 := Classical.byContradiction fun u => h.c1145 a1 u a0
  have b10 : v 108 := Classical.byContradiction fun u => h.c288 b2 b4 b1 b8 u
  have b11 : v 180 := Classical.byContradiction fun u => h.c1152 a1 b8 b9 a0 u
  have b12 : v 115 := Classical.byContradiction fun u => h.c372 b5 b4 b3 b9 u
  exact h.c1552 b6 b10 b12 b7 b11

private theorem c1755 : v 59 → v 81 → False := by
  intro a0 a1
  have b0 : v 23 := Classical.byContradiction fun u => h.c1661 u
  have b1 : v 24 := Classical.byContradiction fun u => h.c1662 u
  have b2 : v 10 := Classical.byContradiction fun u => h.c1648 u
  have b3 : v 26 := Classical.byContradiction fun u => h.c1664 u
  have b4 : v 12 := Classical.byContradiction fun u => h.c1650 u
  have b5 : v 11 := Classical.byContradiction fun u => h.c1649 u
  have b6 : v 137 := Classical.byContradiction fun u => h.c636 b0 b1 b3 a1 u
  have b7 : v 60 := Classical.byContradiction fun u => h.c1287 a0 u a1
  have b8 : v 62 := Classical.byContradiction fun u => h.c1289 a0 u a1
  have b9 : v 115 := Classical.byContradiction fun u => h.c372 b2 b5 b0 a0 u
  have b10 : v 116 := Classical.byContradiction fun u => h.c384 b2 b4 b1 b7 u
  have b11 : v 192 := Classical.byContradiction fun u => h.c1296 a0 b7 b8 a1 u
  have b12 : v 118 := Classical.byContradiction fun u => h.c408 b5 b4 b3 b8 u
  exact h.c1564 b9 b10 b12 b6 b11

private theorem c1756 : v 78 → v 60 → v 52 → v 81 → ¬v 69 → ¬v 70 → ¬v 72 → ¬v 206 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  have b0 : v 24 := Classical.byContradiction fun u => h.c1662 u
  have b1 : v 19 := Classical.byContradiction fun u => h.c1657 u
  have b2 : v 10 := Classical.byContradiction fun u => h.c1648 u
  have b3 : v 21 := Classical.byContradiction fun u => h.c1659 u
  have b4 : v 12 := Classical.byContradiction fun u => h.c1650 u
  have b5 : v 9 := Classical.byContradiction fun u => h.c1647 u
  have b6 : v 116 := Classical.byContradiction fun u => h.c384 b2 b4 b0 a1 u
  have b7 : ¬v 75 := fun u => c1694 h u a0 a3 a7
  have b8 : ¬v 66 := fun u => h.c1373 u a6 a0
  have b9 : v 76 := Classical.byContradiction fun u => h.c1462 b7 u a0 a3 a7
  have b10 : v 132 := Classical.byContradiction fun u => h.c576 b1 b3 b0 b9 u
  have b11 : ¬v 65 := fun u => h.c1349 u a5 b9
  have b12 : v 196 := Classical.byContradiction fun u => c1681 h a6 b7 b9 a0 a3 u
  have b13 : v 55 := Classical.byContradiction fun u => c1741 h u a2 b11 b7 a4 b8 b12
  have b14 : v 57 := Classical.byContradiction fun u => h.c1227 b13 u b9
  have b15 : v 111 := Classical.byContradiction fun u => h.c324 b5 b2 b1 b13 u
  have b16 : v 187 := Classical.byContradiction fun u => h.c1236 b13 b14 a1 b9 u
  have b17 : v 113 := Classical.byContradiction fun u => h.c348 b5 b4 b3 b14 u
  exact h.c1559 b15 b17 b6 b10 b16

private theorem c1757 : ¬v 66 → ¬v 79 → ¬v 73 → ¬v 200 → False := by
  intro a0 a1 a2 a3
  have b0 : ¬v 68 := fun u => h.c1382 a0 u a2
  exact h.c1389 a0 b0 a2 a1 a3

private theorem c1763 : ¬v 31 → ¬v 152 → ¬v 61 → False := by
  intro a0 a1 a2
  have b0 : ¬v 34 := fun u => h.c808 a0 u a2
  have b1 : ¬v 46 := fun u => h.c810 a0 u a2
  exact h.c813 a0 b0 b1 a2 a1

private theorem c1765 : v 31 → v 45 → v 60 → False := by
  intro a0 a1 a2
  have b0 : v 24 := Classical.byContradiction fun u => h.c1662 u
  have b1 : v 10 := Classical.byContradiction fun u => h.c1648 u
  have b2 : v 4 := Classical.byContradiction fun u => h.c1642 u
  have b3 : v 12 := Classical.byContradiction fun u => h.c1650 u
  have b4 : v 6 := Classical.byContradiction fun u => h.c1644 u
  have b5 : v 1 := Classical.byContradiction fun u => h.c1639 u
  have b6 : v 101 := Classical.byContradiction fun u => h.c204 b2 b4 b0 a1 u
  have b7 : v 116 := Classical.byContradiction fun u => h.c384 b1 b3 b0 a2 u
  have b8 : v 87 := Classical.byContradiction fun u => h.c36 b5 b2 b1 a0 u
  have b9 : v 33 := Classical.byContradiction fun u => h.c795 a0 u a2
  have b10 : v 151 := Classical.byContradiction fun u => h.c804 a0 b9 a1 a2 u
  have b11 : v 89 := Classical.byContradiction fun u => h.c60 b5 b4 b3 b9 u
  exact h.c1523 b8 b11 b6 b7 b10

private theorem c1769 : ¬v 45 → v 37 → v 47 → v 60 → v 52 → ¬v 59 → v 51 → False := by
  intro a0 a1 a2 a3 a4 a5 a6
  have b0 : ¬v 69 := fun u => c1754 h u a6
  have b1 : v 36 := Classical.byContradiction fun u => h.c904 u a1 b0
  have b2 : v 180 := Classical.byContradiction fun u => h.c1151 a6 a4 a5 b0 u
  have b3 : ¬v 31 := fun u => h.c797 u a0 a3
  have b4 : ¬v 44 := fun u => h.c1045 u a0 a2
  have b5 : ¬v 29 := fun u => h.c685 u b3 b1
  have b6 : ¬v 32 := fun u => h.c784 b3 u a5
  have b7 : v 150 := Classical.byContradiction fun u => h.c789 b3 b6 b4 a5 u
  have b8 : v 142 := Classical.byContradiction fun u => h.c694 b5 b3 b1 a6 u
  have b9 : v 160 := Classical.byContradiction fun u => h.c911 b1 a1 b4 b0 u
  have b10 : v 143 := Classical.byContradiction fun u => h.c706 b5 b6 a1 a4 u
  exact h.c1587 b8 b10 b7 b9 b2

private theorem c1770 : v 47 → v 60 → v 52 → ¬v 59 → v 51 → ¬v 72 → False := by
  intro a0 a1 a2 a3 a4 a5
  have b0 : ¬v 69 := fun u => c1754 h u a4
  have b1 : v 180 := Classical.byContradiction fun u => h.c1151 a4 a2 a3 b0 u
  have b2 : v 37 := Classical.byContradiction fun u => h.c942 u a0 a5
  have b3 : v 36 := Classical.byContradiction fun u => h.c904 u b2 b0
  have b4 : v 45 := Classical.byContradiction fun u => c1769 h u b2 a0 a1 a2 a3 a4
  have b5 : ¬v 31 := fun u => c1765 h u b4 a1
  have b6 : ¬v 29 := fun u => h.c685 u b5 b3
  have b7 : ¬v 32 := fun u => h.c784 b5 u a3
  have b8 : ¬v 44 := fun u => h.c786 b5 u a3
  have b9 : v 150 := Classical.byContradiction fun u => h.c789 b5 b7 b8 a3 u
  have b10 : v 142 := Classical.byContradiction fun u => h.c694 b6 b5 b3 a4 u
  have b11 : v 143 := Classical.byContradiction fun u => h.c706 b6 b7 b2 a2 u
  have b12 : v 160 := Classical.byContradiction fun u => h.c911 b3 b2 b8 b0 u
  exact h.c1587 b10 b11 b9 b12 b1

private theorem c1771 : v 60 → v 62 → v 52 → v 81 → v 51 → ¬v 84 → ¬v 72 → ¬v 200 → ¬v 206 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  have b0 : ¬v 59 := fun u => c1755 h u a3
  have b1 : ¬v 69 := fun u => c1754 h u a4
  have b2 : ¬v 70 := fun u => c1727 h a4 u
  have b3 : ¬v 73 := fun u => h.c1444 a6 u a5
  have b4 : ¬v 78 := fun u => c1756 h u a0 a2 a3 b1 b2 a6 a8
  have b5 : ¬v 79 := fun u => h.c1492 b4 u a5
  have b6 : v 56 := Classical.byContradiction fun u => h.c1254 u a1 b4
  have b7 : v 66 := Classical.byContradiction fun u => c1757 h u b5 b3 a7
  have b8 : ¬v 50 := fun u => c1713 h u b7
  have b9 : ¬v 68 := fun u => h.c1391 b7 u b3 b5 a7
  have b10 : ¬v 54 := fun u => h.c1132 b8 u b9
  have b11 : ¬v 58 := fun u => h.c1134 b8 u b9
  have b12 : ¬v 63 := fun u => h.c1189 a2 b10 u
  have b13 : v 179 := Classical.byContradiction fun u => h.c1137 b8 b10 b11 b9 u
  have b14 : ¬v 47 := fun u => c1770 h u a0 a2 b0 a4 a6
  have b15 : ¬v 32 := fun u => h.c821 u b14 a1
  have b16 : ¬v 29 := fun u => h.c699 u b15 a2
  have b17 : ¬v 30 := fun u => h.c747 u b15 b6
  have b18 : ¬v 34 := fun u => h.c832 b15 u b12
  have b19 : ¬v 39 := fun u => h.c726 b16 u b10
  have b20 : ¬v 35 := fun u => h.c678 b16 u b8
  have b21 : ¬v 43 := fun u => h.c774 b17 u b11
  have b22 : v 145 := Classical.byContradiction fun u => h.c729 b16 b18 b19 b10 u
  have b23 : v 141 := Classical.byContradiction fun u => h.c681 b16 b17 b20 b8 u
  have b24 : v 159 := Classical.byContradiction fun u => h.c897 b20 b19 b21 b9 u
  have b25 : v 149 := Classical.byContradiction fun u => h.c777 b17 b18 b21 b11 u
  exact h.c1586 b23 b22 b25 b24 b13

private theorem c1772 : ¬v 78 → ¬v 54 → ¬v 34 → ¬v 29 → ¬v 32 → v 62 → ¬v 73 → ¬v 84 → ¬v 200 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  have b0 : ¬v 39 := fun u => h.c726 a3 u a1
  have b1 : v 145 := Classical.byContradiction fun u => h.c729 a3 a2 b0 a1 u
  have b2 : ¬v 79 := fun u => h.c1492 a0 u a7
  have b3 : v 56 := Classical.byContradiction fun u => h.c1254 u a5 a0
  have b4 : v 66 := Classical.byContradiction fun u => c1757 h u b2 a6 a8
  have b5 : ¬v 30 := fun u => h.c747 u a4 b3
  have b6 : ¬v 50 := fun u => c1713 h u b4
  have b7 : ¬v 68 := fun u => h.c1391 b4 u a6 b2 a8
  have b8 : ¬v 35 := fun u => h.c680 b5 u b6
  have b9 : ¬v 58 := fun u => h.c1134 b6 u b7
  have b10 : ¬v 43 := fun u => h.c896 b0 u b7
  have b11 : v 141 := Classical.byContradiction fun u => h.c681 a3 b5 b8 b6 u
  have b12 : v 179 := Classical.byContradiction fun u => h.c1137 b6 a1 b9 b7 u
  have b13 : v 159 := Classical.byContradiction fun u => h.c897 b8 b0 b10 b7 u
  have b14 : v 149 := Classical.byContradiction fun u => h.c777 b5 a2 b10 b9 u
  exact h.c1586 b11 b1 b14 b13 b12

private theorem c1773 : v 78 → ¬v 60 → v 52 → v 81 → ¬v 69 → ¬v 70 → ¬v 72 → ¬v 206 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  have b0 : ¬v 75 := fun u => c1694 h u a0 a3 a7
  have b1 : ¬v 66 := fun u => h.c1373 u a6 a0
  have b2 : v 76 := Classical.byContradiction fun u => h.c1462 b0 u a0 a3 a7
  have b3 : ¬v 65 := fun u => h.c1349 u a5 b2
  have b4 : v 196 := Classical.byContradiction fun u => c1681 h a6 b0 b2 a0 a3 u
  have b5 : ¬v 55 := fun u => h.c1229 u a1 b2
  exact c1741 h b5 a2 b3 b0 a4 b1 b4

private theorem c1774 : ¬v 32 → ¬v 78 → v 62 → v 52 → ¬v 73 → ¬v 84 → ¬v 200 → False := by
  intro a0 a1 a2 a3 a4 a5 a6
  have b0 : ¬v 79 := fun u => h.c1492 a1 u a5
  have b1 : v 66 := Classical.byContradiction fun u => c1757 h u b0 a4 a6
  have b2 : ¬v 50 := fun u => c1713 h u b1
  have b3 : ¬v 68 := fun u => h.c1391 b1 u a4 b0 a6
  have b4 : ¬v 54 := fun u => h.c1132 b2 u b3
  have b5 : ¬v 63 := fun u => h.c1189 a3 b4 u
  have b6 : ¬v 29 := fun u => h.c699 u a0 a3
  have b7 : ¬v 34 := fun u => h.c832 a0 u b5
  exact c1772 h a1 b4 b7 b6 a0 a2 a4 a5 a6

private theorem c1775 : v 62 → v 52 → v 81 → v 51 → ¬v 84 → ¬v 72 → ¬v 200 → ¬v 206 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  have b0 : v 11 := Classical.byContradiction fun u => h.c1649 u
  have b1 : v 12 := Classical.byContradiction fun u => h.c1650 u
  have b2 : v 1 := Classical.byContradiction fun u => h.c1639 u
  have b3 : v 26 := Classical.byContradiction fun u => h.c1664 u
  have b4 : v 6 := Classical.byContradiction fun u => h.c1644 u
  have b5 : v 5 := Classical.byContradiction fun u => h.c1643 u
  have b6 : ¬v 69 := fun u => c1754 h u a3
  have b7 : ¬v 70 := fun u => c1727 h a3 u
  have b8 : ¬v 73 := fun u => h.c1444 a5 u a4
  have b9 : v 118 := Classical.byContradiction fun u => h.c408 b0 b1 b3 a0 u
  have b10 : ¬v 60 := fun u => c1771 h u a0 a1 a2 a3 a4 a5 a6 a7
  have b11 : ¬v 78 := fun u => c1773 h u b10 a1 a2 b6 b7 a5 a7
  have b12 : v 32 := Classical.byContradiction fun u => c1774 h u b11 a0 a1 b8 a4 a6
  have b13 : v 88 := Classical.byContradiction fun u => h.c48 b2 b5 b0 b12 u
  have b14 : v 33 := Classical.byContradiction fun u => h.c819 b12 u a0
  have b15 : v 47 := Classical.byContradiction fun u => h.c821 b12 u a0
  have b16 : v 153 := Classical.byContradiction fun u => h.c828 b12 b14 b15 a0 u
  have b17 : v 89 := Classical.byContradiction fun u => h.c60 b2 b4 b1 b14 u
  have b18 : v 103 := Classical.byContradiction fun u => h.c228 b5 b4 b3 b15 u
  exact h.c1525 b13 b17 b18 b9 b16

private theorem c1776 : ¬v 29 → ¬v 68 → ¬v 50 → False := by
  intro a0 a1 a2
  have b0 : ¬v 54 := fun u => h.c1132 a2 u a1
  have b1 : ¬v 58 := fun u => h.c1134 a2 u a1
  have b2 : v 179 := Classical.byContradiction fun u => h.c1137 a2 b0 b1 a1 u
  have b3 : ¬v 34 := fun u => h.c724 a0 u b0
  have b4 : ¬v 30 := fun u => h.c676 a0 u a2
  have b5 : ¬v 35 := fun u => h.c678 a0 u a2
  have b6 : ¬v 39 := fun u => h.c726 a0 u b0
  have b7 : ¬v 43 := fun u => h.c776 b3 u b1
  have b8 : v 141 := Classical.byContradiction fun u => h.c681 a0 b4 b5 a2 u
  have b9 : v 159 := Classical.byContradiction fun u => h.c897 b5 b6 b7 a1 u
  have b10 : v 145 := Classical.byContradiction fun u => h.c729 a0 b3 b6 b0 u
  have b11 : v 149 := Classical.byContradiction fun u => h.c777 b4 b3 b7 b1 u
  exact h.c1586 b8 b10 b11 b9 b2

private theorem c1777 : v 32 → v 29 → v 52 → False := by
  intro a0 a1 a2
  have b0 : v 8 := Classical.byContradiction fun u => h.c1646 u
  have b1 : v 11 := Classical.byContradiction fun u => h.c1649 u
  have b2 : v 1 := Classical.byContradiction fun u => h.c1639 u
  have b3 : v 16 := Classical.byContradiction fun u => h.c1654 u
  have b4 : v 5 := Classical.byContradiction fun u => h.c1643 u
  have b5 : v 2 := Classical.byContradiction fun u => h.c1640 u
  have b6 : v 85 := Classical.byContradiction fun u => h.c12 b2 b5 b0 a1 u
  have b7 : v 108 := Classical.byContradiction fun u => h.c288 b0 b1 b3 a2 u
  have b8 : v 88 := Classical.byContradiction fun u => h.c48 b2 b4 b1 a0 u
  have b9 : v 37 := Classical.byContradiction fun u => h.c703 a0 u a2
  have b10 : v 93 := Classical.byContradiction fun u => h.c108 b5 b4 b3 b9 u
  have b11 : v 143 := Classical.byContradiction fun u => h.c708 a1 a0 b9 a2 u
  exact h.c1515 b6 b8 b10 b7 b11

private theorem c1778 : v 29 → v 52 → False := by
  intro a0 a1
  have b0 : ¬v 32 := fun u => c1777 h u a0 a1
  exact h.c699 a0 b0 a1

private theorem c1779 : v 52 → v 81 → v 51 → ¬v 84 → ¬v 72 → ¬v 200 → ¬v 206 → False := by
  intro a0 a1 a2 a3 a4 a5 a6
  have b0 : ¬v 69 := fun u => c1754 h u a2
  have b1 : ¬v 70 := fun u => c1727 h a2 u
  have b2 : ¬v 73 := fun u => h.c1444 a4 u a3
  have b3 : ¬v 62 := fun u => c1775 h u a0 a1 a2 a3 a4 a5 a6
  have b4 : ¬v 60 := fun u => h.c1291 u b3 a1
  have b5 : ¬v 78 := fun u => c1773 h u b4 a0 a1 b0 b1 a4 a6
  have b6 : ¬v 79 := fun u => h.c1492 b5 u a3
  have b7 : v 66 := Classical.byContradiction fun u => c1757 h u b6 b2 a5
  have b8 : ¬v 50 := fun u => c1713 h u b7
  have b9 : ¬v 68 := fun u => h.c1391 b7 u b2 b6 a5
  have b10 : v 29 := Classical.byContradiction fun u => c1776 h u b9 b8
  exact c1778 h b10 a0

private theorem c1780 : ¬v 52 → ¬v 84 → ¬v 72 → v 205 → False := by
  intro a0 a1 a2 a3
  have b0 : ¬v 74 := fun u => h.c1446 a2 u a1
  have b1 : ¬v 73 := fun u => h.c1444 a2 u a1
  have b2 : ¬v 53 := fun u => h.c1180 a0 u a2
  have b3 : ¬v 62 := fun u => h.c1182 a0 u a2
  have b4 : ¬v 54 := fun u => h.c1192 a0 u b1
  have b5 : ¬v 63 := fun u => h.c1194 a0 u b1
  have b6 : ¬v 64 := fun u => h.c1206 b2 u b0
  have b7 : v 185 := Classical.byContradiction fun u => h.c1209 b2 b4 b6 b0 u
  have b8 : v 195 := Classical.byContradiction fun u => h.c1329 b3 b5 b6 a1 u
  exact c1736 h a0 b1 b7 b8 b5 b4 b2 a2 a3

private theorem c1781 : v 81 → v 52 → ¬v 84 → ¬v 72 → ¬v 200 → ¬v 206 → False := by
  intro a0 a1 a2 a3 a4 a5
  have b0 : ¬v 69 := fun u => h.c1409 u a3 a0
  have b1 : ¬v 51 := fun u => c1779 h a1 a0 u a2 a3 a4 a5
  exact h.c1144 b1 a1 b0

private theorem c1782 : ¬v 84 → ¬v 72 → ¬v 200 → ¬v 202 → v 204 → v 205 → ¬v 206 → False := by
  intro a0 a1 a2 a3 a4 a5 a6
  have b0 : v 52 := Classical.byContradiction fun u => c1780 h u a0 a1 a5
  have b1 : ¬v 81 := fun u => c1781 h u b0 a0 a1 a2 a6
  have b2 : v 69 := Classical.byContradiction fun u => c1696 h u b1 a3
  have b3 : ¬v 70 := fun u => h.c1415 b2 u a1 b1 a3
  have b4 : ¬v 83 := fun u => h.c1506 b1 u a0
  have b5 : ¬v 51 := fun u => c1754 h b2 u
  exact c1752 h b5 b4 a0 a1 b3 a4

private theorem c1783 : ¬v 29 → ¬v 51 → ¬v 70 → False := by
  intro a0 a1 a2
  have b0 : ¬v 60 := fun u => h.c1158 a1 u a2
  have b1 : ¬v 53 := fun u => h.c1156 a1 u a2
  have b2 : v 181 := Classical.byContradiction fun u => h.c1161 a1 b1 b0 a2 u
  have b3 : ¬v 31 := fun u => h.c688 a0 u a1
  have b4 : ¬v 36 := fun u => h.c690 a0 u a1
  have b5 : ¬v 33 := fun u => h.c712 a0 u b1
  have b6 : ¬v 38 := fun u => h.c714 a0 u b1
  have b7 : ¬v 45 := fun u => h.c798 b3 u b0
  have b8 : v 151 := Classical.byContradiction fun u => h.c801 b3 b5 b7 b0 u
  have b9 : v 142 := Classical.byContradiction fun u => h.c693 a0 b3 b4 a1 u
  have b10 : v 144 := Classical.byContradiction fun u => h.c717 a0 b5 b6 b1 u
  have b11 : v 161 := Classical.byContradiction fun u => h.c921 b4 b6 b7 a2 u
  exact h.c1588 b9 b10 b8 b11 b2

private theorem c1784 : ¬v 83 → ¬v 51 → ¬v 70 → v 204 → False := by
  intro a0 a1 a2 a3
  have b0 : ¬v 60 := fun u => h.c1158 a1 u a2
  have b1 : ¬v 53 := fun u => h.c1156 a1 u a2
  have b2 : v 181 := Classical.byContradiction fun u => h.c1161 a1 b1 b0 a2 u
  have b3 : ¬v 71 := fun u => h.c1432 a2 u a0
  have b4 : ¬v 74 := fun u => h.c1434 a2 u a0
  have b5 : ¬v 61 := fun u => h.c1312 b0 u a0
  have b6 : ¬v 64 := fun u => h.c1314 b0 u a0
  have b7 : v 194 := Classical.byContradiction fun u => h.c1317 b0 b5 b6 a0 u
  have b8 : ¬v 54 := fun u => h.c1168 a1 u b3
  have b9 : v 182 := Classical.byContradiction fun u => h.c1173 a1 b8 b5 b3 u
  have b10 : v 185 := Classical.byContradiction fun u => h.c1209 b1 b8 b6 b4 u
  exact h.c1626 b2 b9 b10 b7 a3

private theorem c1785 : v 66 → ¬v 50 → ¬v 70 → ¬v 78 → ¬v 81 → ¬v 202 → ¬v 206 → False := by
  intro a0 a1 a2 a3 a4 a5 a6
  have b0 : v 20 := Classical.byContradiction fun u => h.c1658 u
  have b1 : v 16 := Classical.byContradiction fun u => h.c1654 u
  have b2 : v 14 := Classical.byContradiction fun u => h.c1652 u
  have b3 : v 75 := Classical.byContradiction fun u => c1715 h u a3 a4 a6
  have b4 : ¬v 76 := fun u => c1718 h a3 u b3 a6
  have b5 : v 69 := Classical.byContradiction fun u => c1696 h u a4 a5
  have b6 : v 122 := Classical.byContradiction fun u => h.c456 b2 b1 b0 a0 u
  have b7 : ¬v 196 := fun u => c1721 h b5 a3 a1 b6 u a5 a6
  have b8 : ¬v 197 := fun u => c1714 h b3 a0 a3 b5 a4 u b7 a6
  have b9 : ¬v 65 := fun u => h.c1344 u a0 b5 b3 b7
  have b10 : ¬v 67 := fun u => h.c1346 b9 u a2
  exact h.c1353 b9 b10 a2 b4 b8

private theorem c1786 : ¬v 50 → ¬v 78 → ¬v 81 → ¬v 72 → ¬v 202 → ¬v 206 → False := by
  intro a0 a1 a2 a3 a4 a5
  have b0 : v 75 := Classical.byContradiction fun u => c1715 h u a1 a2 a5
  have b1 : ¬v 76 := fun u => c1718 h a1 u b0 a5
  have b2 : v 69 := Classical.byContradiction fun u => c1696 h u a2 a4
  have b3 : ¬v 70 := fun u => h.c1415 b2 u a3 a2 a4
  have b4 : ¬v 66 := fun u => c1785 h u a0 b3 a1 a2 a4 a5
  have b5 : ¬v 67 := fun u => h.c1370 b4 u a3
  have b6 : ¬v 65 := fun u => h.c1333 u b4 b2
  have b7 : ¬v 197 := fun u => c1717 h b1 u b6 a0
  exact h.c1353 b6 b5 b3 b1 b7

private theorem c1787 : ¬v 72 → ¬v 200 → ¬v 202 → v 204 → v 205 → ¬v 206 → v 209 → v 210 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  have b0 : v 8 := Classical.byContradiction fun u => h.c1646 u
  have b1 : v 9 := Classical.byContradiction fun u => h.c1647 u
  have b2 : v 1 := Classical.byContradiction fun u => h.c1639 u
  have b3 : v 14 := Classical.byContradiction fun u => h.c1652 u
  have b4 : v 3 := Classical.byContradiction fun u => h.c1641 u
  have b5 : v 2 := Classical.byContradiction fun u => h.c1640 u
  have b6 : v 84 := Classical.byContradiction fun u => c1782 h u a0 a1 a2 a3 a4 a5
  have b7 : ¬v 81 := fun u => c1735 h b6 u a7
  have b8 : ¬v 78 := fun u => c1750 h b6 u a6
  have b9 : v 69 := Classical.byContradiction fun u => c1696 h u b7 a2
  have b10 : ¬v 70 := fun u => h.c1415 b9 u a0 b7 a2
  have b11 : ¬v 51 := fun u => c1754 h b9 u
  have b12 : v 29 := Classical.byContradiction fun u => c1783 h u b11 b10
  have b13 : v 85 := Classical.byContradiction fun u => h.c12 b2 b5 b0 b12 u
  have b14 : v 50 := Classical.byContradiction fun u => c1786 h u b8 b7 a0 a2 a5
  have b15 : v 106 := Classical.byContradiction fun u => h.c264 b0 b1 b3 b14 u
  have b16 : v 30 := Classical.byContradiction fun u => h.c675 b12 u b14
  have b17 : v 35 := Classical.byContradiction fun u => h.c677 b12 u b14
  have b18 : v 86 := Classical.byContradiction fun u => h.c24 b2 b4 b1 b16 u
  have b19 : v 91 := Classical.byContradiction fun u => h.c84 b5 b4 b3 b17 u
  have b20 : v 141 := Classical.byContradiction fun u => h.c684 b12 b16 b17 b14 u
  exact h.c1513 b13 b18 b19 b15 b20

private theorem c1788 : v 29 → v 50 → False := by
  intro a0 a1
  have b0 : v 8 := Classical.byContradiction fun u => h.c1646 u
  have b1 : v 9 := Classical.byContradiction fun u => h.c1647 u
  have b2 : v 1 := Classical.byContradiction fun u => h.c1639 u
  have b3 : v 14 := Classical.byContradiction fun u => h.c1652 u
  have b4 : v 3 := Classical.byContradiction fun u => h.c1641 u
  have b5 : v 2 := Classical.byContradiction fun u => h.c1640 u
  have b6 : v 106 := Classical.byContradiction fun u => h.c264 b0 b1 b3 a1 u
  have b7 : v 85 := Classical.byContradiction fun u => h.c12 b2 b5 b0 a0 u
  have b8 : v 30 := Classical.byContradiction fun u => h.c675 a0 u a1
  have b9 : v 35 := Classical.byContradiction fun u => h.c677 a0 u a1
  have b10 : v 86 := Classical.byContradiction fun u => h.c24 b2 b4 b1 b8 u
  have b11 : v 91 := Classical.byContradiction fun u => h.c84 b5 b4 b3 b9 u
  have b12 : v 141 := Classical.byContradiction fun u => h.c684 a0 b8 b9 a1 u
  exact h.c1513 b7 b10 b11 b6 b12

private theorem c1789 : ¬v 60 → ¬v 33 → ¬v 31 → ¬v 83 → False := by
  intro a0 a1 a2 a3
  have b0 : ¬v 61 := fun u => h.c1312 a0 u a3
  have b1 : ¬v 64 := fun u => h.c1314 a0 u a3
  have b2 : ¬v 45 := fun u => h.c798 a2 u a0
  have b3 : ¬v 34 := fun u => h.c808 a2 u b0
  have b4 : ¬v 46 := fun u => h.c810 a2 u b0
  have b5 : v 152 := Classical.byContradiction fun u => c1763 h a2 u b0
  have b6 : ¬v 49 := fun u => h.c846 a1 u b1
  have b7 : v 194 := Classical.byContradiction fun u => h.c1317 a0 b0 b1 a3 u
  have b8 : v 151 := Classical.byContradiction fun u => h.c801 a2 a1 b2 a0 u
  have b9 : v 155 := Classical.byContradiction fun u => h.c849 a1 b3 b6 b1 u
  have b10 : v 174 := Classical.byContradiction fun u => h.c1077 b2 b4 b6 a3 u
  exact h.c1601 b8 b5 b9 b10 b7

private theorem c1791 : v 68 → v 50 → False := by
  intro a0 a1
  have b0 : v 14 := Classical.byContradiction fun u => h.c1652 u
  have b1 : v 18 := Classical.byContradiction fun u => h.c1656 u
  have b2 : v 8 := Classical.byContradiction fun u => h.c1646 u
  have b3 : v 22 := Classical.byContradiction fun u => h.c1660 u
  have b4 : v 13 := Classical.byContradiction fun u => h.c1651 u
  have b5 : v 9 := Classical.byContradiction fun u => h.c1647 u
  have b6 : v 106 := Classical.byContradiction fun u => h.c264 b2 b5 b0 a1 u
  have b7 : v 124 := Classical.byContradiction fun u => h.c480 b0 b1 b3 a0 u
  have b8 : v 54 := Classical.byContradiction fun u => h.c1131 a1 u a0
  have b9 : v 58 := Classical.byContradiction fun u => h.c1135 b8 u a0
  have b10 : v 110 := Classical.byContradiction fun u => h.c312 b2 b4 b1 b8 u
  have b11 : v 114 := Classical.byContradiction fun u => h.c360 b5 b4 b3 b9 u
  have b12 : v 179 := Classical.byContradiction fun u => h.c1140 a1 b8 b9 a0 u
  exact h.c1551 b6 b10 b11 b7 b12

private theorem c1792 : v 50 → ¬v 51 → v 70 → v 201 → v 204 → v 208 → False := by
  intro a0 a1 a2 a3 a4 a5
  have b0 : ¬v 65 := fun u => h.c1095 a0 a1 u
  have b1 : ¬v 67 := fun u => c1748 h a0 u
  have b2 : v 76 := Classical.byContradiction fun u => h.c1350 b0 a2 u
  have b3 : v 197 := Classical.byContradiction fun u => h.c1354 b0 b1 a2 b2 u
  have b4 : ¬v 198 := fun u => h.c1635 b3 u a3 a4 a5
  have b5 : v 77 := Classical.byContradiction fun u => c1702 h u b0 b4
  have b6 : ¬v 29 := fun u => c1788 h u a0
  have b7 : ¬v 31 := fun u => h.c688 b6 u a1
  have b8 : ¬v 36 := fun u => h.c690 b6 u a1
  have b9 : v 142 := Classical.byContradiction fun u => h.c693 b6 b7 b8 a1 u
  have b10 : ¬v 68 := fun u => c1791 h u a0
  have b11 : ¬v 71 := fun u => h.c1366 b0 b10 u b5 b4
  have b12 : ¬v 54 := fun u => h.c1168 a1 u b11
  have b13 : ¬v 61 := fun u => h.c1170 a1 u b11
  have b14 : v 182 := Classical.byContradiction fun u => h.c1173 a1 b12 b13 b11 u
  have b15 : ¬v 39 := fun u => h.c928 b8 u b11
  have b16 : ¬v 46 := fun u => h.c930 b8 u b11
  have b17 : v 162 := Classical.byContradiction fun u => h.c933 b8 b15 b16 b11 u
  have b18 : ¬v 34 := fun u => h.c724 b6 u b12
  have b19 : v 152 := Classical.byContradiction fun u => c1763 h b7 u b13
  have b20 : v 145 := Classical.byContradiction fun u => h.c729 b6 b18 b15 b12 u
  exact h.c1589 b9 b20 b19 b17 b14

private theorem c1793 : ¬v 66 → ¬v 52 → ¬v 65 → ¬v 50 → v 59 → v 69 → False := by
  intro a0 a1 a2 a3 a4 a5
  have b0 : ¬v 51 := fun u => c1754 h a5 u
  have b1 : v 180 := Classical.byContradiction fun u => h.c1150 b0 a1 a4 a5 u
  have b2 : ¬v 55 := fun u => h.c1098 a3 u a2
  have b3 : v 75 := Classical.byContradiction fun u => h.c1338 a2 a5 u
  have b4 : ¬v 56 := fun u => h.c1110 a3 u a0
  have b5 : v 196 := Classical.byContradiction fun u => c1697 h a0 b3 a5 u
  have b6 : v 186 := Classical.byContradiction fun u => h.c1222 b2 b4 a4 b3 u
  exact c1744 h a3 b6 a2 b1 a1 b0 a0 b5

private theorem c1794 : v 66 → v 78 → v 128 → False := by
  intro a0 a1 a2
  have b0 : v 26 := Classical.byContradiction fun u => h.c1664 u
  have b1 : v 20 := Classical.byContradiction fun u => h.c1658 u
  have b2 : v 16 := Classical.byContradiction fun u => h.c1654 u
  have b3 : v 21 := Classical.byContradiction fun u => h.c1659 u
  have b4 : v 17 := Classical.byContradiction fun u => h.c1655 u
  have b5 : v 14 := Classical.byContradiction fun u => h.c1652 u
  have b6 : v 134 := Classical.byContradiction fun u => h.c600 b1 b3 b0 a1 u
  have b7 : v 122 := Classical.byContradiction fun u => h.c456 b5 b2 b1 a0 u
  have b8 : v 199 := Classical.byContradiction fun u => c1719 h a1 a0 u
  have b9 : v 67 := Classical.byContradiction fun u => h.c1371 a0 u a1
  have b10 : ¬v 123 := fun u => h.c1571 b7 u a2 b6 b8
  exact h.c468 b5 b4 b3 b9 b10

private theorem c1795 : ¬v 65 → ¬v 50 → v 70 → v 59 → v 69 → v 128 → ¬v 206 → False := by
  intro a0 a1 a2 a3 a4 a5 a6
  have b0 : v 75 := Classical.byContradiction fun u => h.c1338 a0 a4 u
  have b1 : v 76 := Classical.byContradiction fun u => h.c1350 a0 a2 u
  have b2 : v 78 := Classical.byContradiction fun u => c1718 h u b1 b0 a6
  have b3 : ¬v 66 := fun u => c1794 h u b2 a5
  have b4 : ¬v 52 := fun u => h.c1108 a1 u b3
  exact c1793 h b3 b4 a0 a1 a3 a4

private theorem c1796 : ¬v 81 → ¬v 84 → v 72 → v 201 → ¬v 202 → v 204 → ¬v 206 → v 208 → v 210 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  have b0 : v 17 := Classical.byContradiction fun u => h.c1655 u
  have b1 : v 26 := Classical.byContradiction fun u => h.c1664 u
  have b2 : v 20 := Classical.byContradiction fun u => h.c1658 u
  have b3 : v 16 := Classical.byContradiction fun u => h.c1654 u
  have b4 : v 14 := Classical.byContradiction fun u => h.c1652 u
  have b5 : v 128 := Classical.byContradiction fun u => h.c528 b3 b0 b1 a2 u
  have b6 : v 69 := Classical.byContradiction fun u => c1696 h u a0 a4
  have b7 : v 59 := Classical.byContradiction fun u => c1746 h a1 u a0 a8
  have b8 : v 70 := Classical.byContradiction fun u => h.c1412 u a2 a0
  have b9 : ¬v 51 := fun u => c1754 h b6 u
  have b10 : ¬v 50 := fun u => c1792 h u b9 b8 a3 a5 a7
  have b11 : v 65 := Classical.byContradiction fun u => c1795 h u b10 b8 b7 b6 b5 a6
  have b12 : v 66 := Classical.byContradiction fun u => h.c1333 b11 u b6
  have b13 : v 67 := Classical.byContradiction fun u => h.c1345 b11 u b8
  have b14 : ¬v 76 := fun u => c1743 h b11 u b13 b8
  have b15 : v 122 := Classical.byContradiction fun u => h.c456 b4 b3 b2 b12 u
  have b16 : ¬v 78 := fun u => c1794 h b12 u b5
  have b17 : v 75 := Classical.byContradiction fun u => h.c1461 u b14 b16 a0 a6
  have b18 : ¬v 196 := fun u => c1721 h b6 b16 b10 b15 u a4 a6
  exact h.c1344 b11 b12 b6 b17 b18

private theorem c1797 : v 69 → v 81 → v 72 → ¬v 202 → False := by
  intro a0 a1 a2 a3
  have b0 : v 70 := Classical.byContradiction fun u => h.c1407 a0 u a1
  exact h.c1416 a0 b0 a2 a1 a3

private theorem c1798 : v 65 → ¬v 50 → v 70 → ¬v 69 → v 81 → ¬v 84 → v 72 → ¬v 206 → v 209 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  have b0 : ¬v 59 := fun u => c1755 h u a4
  have b1 : ¬v 51 := fun u => c1727 h u a2
  have b2 : ¬v 52 := fun u => h.c1144 b1 u a3
  have b3 : v 180 := Classical.byContradiction fun u => h.c1149 b1 b2 b0 a3 u
  have b4 : ¬v 75 := fun u => h.c1337 a0 a3 u
  have b5 : v 67 := Classical.byContradiction fun u => h.c1345 a0 u a2
  have b6 : ¬v 76 := fun u => c1743 h a0 u b5 a2
  have b7 : ¬v 78 := fun u => h.c1462 b4 b6 u a4 a7
  have b8 : v 66 := Classical.byContradiction fun u => h.c1374 u a6 b7
  have b9 : ¬v 79 := fun u => h.c1492 b7 u a5
  have b10 : ¬v 80 := fun u => h.c1494 b7 u a5
  have b11 : v 196 := Classical.byContradiction fun u => h.c1343 a0 b8 a3 b4 u
  have b12 : ¬v 57 := fun u => c1728 h u b3 b0 b2 b1 a0 b4 b7 b8 b11
  have b13 : ¬v 64 := fun u => h.c1278 b12 u b10
  have b14 : v 56 := Classical.byContradiction fun u => c1731 h b13 a5 b9 u b12 b7 a8
  have b15 : v 55 := Classical.byContradiction fun u => h.c1214 u b14 b0
  have b16 : v 176 := Classical.byContradiction fun u => h.c1102 a1 b1 b15 a0 u
  exact c1722 h b14 b16 b15 b3 b0 b2 b4 b8 b11

private theorem c1799 : ¬v 50 → v 70 → ¬v 69 → v 81 → ¬v 84 → v 72 → ¬v 206 → v 209 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  have b0 : ¬v 59 := fun u => c1755 h u a3
  have b1 : ¬v 51 := fun u => c1727 h u a1
  have b2 : ¬v 52 := fun u => h.c1144 b1 u a2
  have b3 : v 180 := Classical.byContradiction fun u => h.c1149 b1 b2 b0 a2 u
  have b4 : ¬v 65 := fun u => c1798 h u a0 a1 a2 a3 a4 a5 a6 a7
  have b5 : ¬v 66 := fun u => h.c1334 b4 u a2
  have b6 : ¬v 55 := fun u => h.c1098 a0 u b4
  have b7 : ¬v 56 := fun u => h.c1110 a0 u b5
  have b8 : v 78 := Classical.byContradiction fun u => h.c1374 b5 a5 u
  have b9 : ¬v 75 := fun u => c1694 h u b8 a3 a6
  have b10 : v 196 := Classical.byContradiction fun u => h.c1341 b4 b5 a2 b9 u
  have b11 : v 186 := Classical.byContradiction fun u => h.c1221 b6 b7 b0 b9 u
  exact c1744 h a0 b11 b4 b3 b2 b1 b5 b10

private theorem c1800 : v 201 → ¬v 202 → v 204 → v 205 → ¬v 206 → v 208 → v 209 → v 210 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  have b0 : ¬v 200 := fun u => c1753 h u a0 a1 a2 a3 a4 a6 a7
  have b1 : v 72 := Classical.byContradiction fun u => c1787 h u b0 a1 a2 a3 a4 a6 a7
  have b2 : ¬v 84 := fun u => c1747 h u b1 a3
  have b3 : v 81 := Classical.byContradiction fun u => c1796 h u b2 b1 a0 a1 a2 a4 a5 a7
  have b4 : ¬v 69 := fun u => c1797 h u b3 b1 a1
  have b5 : v 70 := Classical.byContradiction fun u => h.c1414 b4 u b1 b3 a1
  have b6 : ¬v 51 := fun u => c1727 h u b5
  have b7 : v 50 := Classical.byContradiction fun u => c1799 h u b5 b4 b3 b2 b1 a4 a6
  exact c1792 h b7 b6 b5 a0 a2 a5

private theorem c1801 : v 72 → ¬v 84 → ¬v 69 → ¬v 202 → ¬v 206 → v 209 → False := by
  intro a0 a1 a2 a3 a4 a5
  have b0 : v 81 := Classical.byContradiction fun u => c1696 h a2 u a3
  have b1 : ¬v 59 := fun u => c1755 h u b0
  have b2 : v 70 := Classical.byContradiction fun u => h.c1414 a2 u a0 b0 a3
  have b3 : ¬v 51 := fun u => c1727 h u b2
  have b4 : v 50 := Classical.byContradiction fun u => c1799 h u b2 a2 b0 a1 a0 a4 a5
  have b5 : ¬v 52 := fun u => h.c1144 b3 u a2
  have b6 : v 180 := Classical.byContradiction fun u => h.c1149 b3 b5 b1 a2 u
  have b7 : ¬v 29 := fun u => c1788 h u b4
  have b8 : ¬v 31 := fun u => h.c688 b7 u b3
  have b9 : ¬v 36 := fun u => h.c690 b7 u b3
  have b10 : ¬v 32 := fun u => h.c700 b7 u b5
  have b11 : ¬v 37 := fun u => h.c702 b7 u b5
  have b12 : ¬v 44 := fun u => h.c786 b8 u b1
  have b13 : v 142 := Classical.byContradiction fun u => h.c693 b7 b8 b9 b3 u
  have b14 : v 143 := Classical.byContradiction fun u => h.c705 b7 b10 b11 b5 u
  have b15 : v 150 := Classical.byContradiction fun u => h.c789 b8 b10 b12 b1 u
  have b16 : v 160 := Classical.byContradiction fun u => h.c909 b9 b11 b12 a2 u
  exact h.c1587 b13 b14 b15 b16 b6

private theorem c1802 : v 78 → v 52 → ¬v 206 → v 81 → ¬v 69 → ¬v 70 → ¬v 72 → False := by
  intro a0 a1 a2 a3 a4 a5 a6
  have b0 : ¬v 60 := fun u => c1756 h a0 u a1 a3 a4 a5 a6 a2
  exact c1773 h a0 b0 a1 a3 a4 a5 a6 a2

private theorem c1803 : v 50 → ¬v 80 → ¬v 74 → ¬v 201 → False := by
  intro a0 a1 a2 a3
  have b0 : ¬v 67 := fun u => c1748 h a0 u
  have b1 : ¬v 68 := fun u => c1791 h u a0
  exact h.c1401 b0 b1 a2 a1 a3

private theorem c1804 : ¬v 69 → ¬v 201 → ¬v 202 → v 205 → ¬v 206 → v 209 → v 210 → False := by
  intro a0 a1 a2 a3 a4 a5 a6
  have b0 : v 81 := Classical.byContradiction fun u => c1696 h a0 u a2
  have b1 : ¬v 84 := fun u => c1735 h u b0 a6
  have b2 : ¬v 72 := fun u => c1801 h u b1 a0 a2 a4 a5
  have b3 : ¬v 70 := fun u => h.c1406 a0 u b2
  have b4 : ¬v 74 := fun u => h.c1446 b2 u b1
  have b5 : v 52 := Classical.byContradiction fun u => c1780 h u b1 b2 a3
  have b6 : ¬v 29 := fun u => c1778 h u b5
  have b7 : ¬v 78 := fun u => c1802 h u b5 a4 b0 a0 b3 b2
  have b8 : ¬v 80 := fun u => h.c1494 b7 u b1
  have b9 : ¬v 50 := fun u => c1803 h u b8 b4 a1
  have b10 : v 68 := Classical.byContradiction fun u => c1776 h b6 u b9
  have b11 : v 67 := Classical.byContradiction fun u => h.c1394 u b10 b4
  exact h.c1403 b11 b10 b4 b8 a1

private theorem c1805 : ¬v 72 → v 69 → ¬v 202 → v 204 → ¬v 206 → v 209 → False := by
  intro a0 a1 a2 a3 a4 a5
  have b0 : ¬v 51 := fun u => c1754 h a1 u
  have b1 : ¬v 81 := fun u => h.c1409 a1 a0 u
  have b2 : ¬v 70 := fun u => h.c1415 a1 u a0 b1 a2
  have b3 : v 29 := Classical.byContradiction fun u => c1783 h u b0 b2
  have b4 : v 83 := Classical.byContradiction fun u => c1784 h u b0 b2 a3
  have b5 : ¬v 50 := fun u => c1788 h b3 u
  have b6 : v 84 := Classical.byContradiction fun u => h.c1506 b1 b4 u
  have b7 : v 78 := Classical.byContradiction fun u => c1786 h b5 u b1 a0 a2 a4
  exact c1750 h b6 b7 a5

private theorem c1806 : ¬v 80 → v 50 → ¬v 201 → False := by
  intro a0 a1 a2
  have b0 : ¬v 67 := fun u => c1748 h a1 u
  have b1 : ¬v 74 := fun u => h.c1398 b0 u a0
  exact c1803 h a1 a0 b1 a2

private theorem c1807 : ¬v 60 → ¬v 31 → ¬v 83 → False := by
  intro a0 a1 a2
  have b0 : ¬v 33 := fun u => h.c796 a1 u a0
  exact c1789 h a0 b0 a1 a2

private theorem c1808 : ¬v 44 → ¬v 81 → ¬v 84 → v 210 → False := by
  intro a0 a1 a2 a3
  have b0 : ¬v 83 := fun u => h.c1506 a1 u a2
  have b1 : ¬v 82 := fun u => h.c1504 a1 u a2
  have b2 : ¬v 45 := fun u => h.c1048 a0 u a1
  have b3 : ¬v 47 := fun u => h.c1050 a0 u a1
  have b4 : v 172 := Classical.byContradiction fun u => h.c1053 a0 b2 b3 a1 u
  have b5 : ¬v 48 := fun u => h.c1062 a0 u b1
  have b6 : ¬v 46 := fun u => h.c1060 a0 u b1
  have b7 : v 173 := Classical.byContradiction fun u => h.c1065 a0 b6 b5 b1 u
  have b8 : ¬v 49 := fun u => h.c1074 b2 u b0
  have b9 : v 174 := Classical.byContradiction fun u => h.c1077 b2 b6 b8 b0 u
  have b10 : v 175 := Classical.byContradiction fun u => h.c1089 b3 b5 b8 a2 u
  exact h.c1617 b4 b7 b9 b10 a3

private theorem c1809 : ¬v 52 → ¬v 29 → v 44 → v 59 → v 69 → False := by
  intro a0 a1 a2 a3 a4
  have b0 : ¬v 51 := fun u => c1754 h a4 u
  have b1 : ¬v 31 := fun u => h.c688 a1 u b0
  have b2 : ¬v 36 := fun u => h.c690 a1 u b0
  have b3 : v 142 := Classical.byContradiction fun u => h.c693 a1 b1 b2 b0 u
  have b4 : v 180 := Classical.byContradiction fun u => h.c1150 b0 a0 a3 a4 u
  have b5 : ¬v 32 := fun u => h.c700 a1 u a0
  have b6 : ¬v 37 := fun u => h.c702 a1 u a0
  have b7 : v 143 := Classical.byContradiction fun u => h.c705 a1 b5 b6 a0 u
  have b8 : v 150 := Classical.byContradiction fun u => h.c790 b1 b5 a2 a3 u
  have b9 : v 160 := Classical.byContradiction fun u => h.c910 b2 b6 a2 a4 u
  exact h.c1587 b3 b7 b8 b9 b4

private theorem c1810 : v 52 → v 72 → False := by
  intro a0 a1
  have b0 : v 16 := Classical.byContradiction fun u => h.c1654 u
  have b1 : v 17 := Classical.byContradiction fun u => h.c1655 u
  have b2 : v 8 := Classical.byContradiction fun u => h.c1646 u
  have b3 : v 26 := Classical.byContradiction fun u => h.c1664 u
  have b4 : v 12 := Classical.byContradiction fun u => h.c1650 u
  have b5 : v 11 := Classical.byContradiction fun u => h.c1649 u
  have b6 : v 128 := Classical.byContradiction fun u => h.c528 b0 b1 b3 a1 u
  have b7 : v 108 := Classical.byContradiction fun u => h.c288 b2 b5 b0 a0 u
  have b8 : v 53 := Classical.byContradiction fun u => h.c1179 a0 u a1
  have b9 : v 62 := Classical.byContradiction fun u => h.c1181 a0 u a1
  have b10 : v 109 := Classical.byContradiction fun u => h.c300 b2 b4 b1 b8 u
  have b11 : v 183 := Classical.byContradiction fun u => h.c1188 a0 b8 b9 a1 u
  have b12 : v 118 := Classical.byContradiction fun u => h.c408 b5 b4 b3 b9 u
  exact h.c1555 b7 b10 b12 b6 b11

private theorem c1811 : ¬v 202 → v 204 → v 210 → v 205 → ¬v 206 → v 208 → v 209 → False := by
  intro a0 a1 a2 a3 a4 a5 a6
  have b0 : v 14 := Classical.byContradiction fun u => h.c1652 u
  have b1 : v 16 := Classical.byContradiction fun u => h.c1654 u
  have b2 : v 20 := Classical.byContradiction fun u => h.c1658 u
  have b3 : v 17 := Classical.byContradiction fun u => h.c1655 u
  have b4 : v 26 := Classical.byContradiction fun u => h.c1664 u
  have b5 : ¬v 201 := fun u => c1800 h u a0 a1 a3 a4 a5 a6 a2
  have b6 : v 69 := Classical.byContradiction fun u => c1804 h u b5 a0 a3 a4 a6 a2
  have b7 : v 72 := Classical.byContradiction fun u => c1805 h u b6 a0 a1 a4 a6
  have b8 : v 128 := Classical.byContradiction fun u => h.c528 b1 b3 b4 b7 u
  have b9 : ¬v 84 := fun u => c1747 h u b7 a3
  have b10 : v 70 := Classical.byContradiction fun u => h.c1405 b6 u b7
  have b11 : ¬v 81 := fun u => c1797 h b6 u b7 a0
  have b12 : v 59 := Classical.byContradiction fun u => c1746 h b9 u b11 a2
  have b13 : v 44 := Classical.byContradiction fun u => c1808 h u b11 b9 a2
  have b14 : ¬v 52 := fun u => c1810 h u b7
  have b15 : v 29 := Classical.byContradiction fun u => c1809 h b14 u b13 b12 b6
  have b16 : ¬v 50 := fun u => c1788 h b15 u
  have b17 : v 65 := Classical.byContradiction fun u => c1795 h u b16 b10 b12 b6 b8 a4
  have b18 : v 67 := Classical.byContradiction fun u => h.c1345 b17 u b10
  have b19 : v 66 := Classical.byContradiction fun u => h.c1333 b17 u b6
  have b20 : ¬v 76 := fun u => c1743 h b17 u b18 b10
  have b21 : v 122 := Classical.byContradiction fun u => h.c456 b0 b1 b2 b19 u
  have b22 : ¬v 78 := fun u => c1794 h b19 u b8
  have b23 : v 75 := Classical.byContradiction fun u => h.c1461 u b20 b22 b11 a4
  have b24 : ¬v 196 := fun u => c1721 h b6 b22 b16 b21 u a0 a4
  exact h.c1344 b17 b19 b6 b23 b24

private theorem c1812 : v 72 → v 59 → ¬v 50 → v 69 → ¬v 206 → False := by
  intro a0 a1 a2 a3 a4
  have b0 : v 15 := Classical.byContradiction fun u => h.c1653 u
  have b1 : v 23 := Classical.byContradiction fun u => h.c1661 u
  have b2 : v 26 := Classical.byContradiction fun u => h.c1664 u
  have b3 : v 17 := Classical.byContradiction fun u => h.c1655 u
  have b4 : v 20 := Classical.byContradiction fun u => h.c1658 u
  have b5 : v 16 := Classical.byContradiction fun u => h.c1654 u
  have b6 : v 14 := Classical.byContradiction fun u => h.c1652 u
  have b7 : ¬v 81 := fun u => c1755 h a1 u
  have b8 : v 125 := Classical.byContradiction fun u => h.c492 b0 b5 b1 a3 u
  have b9 : v 128 := Classical.byContradiction fun u => h.c528 b5 b3 b2 a0 u
  have b10 : v 70 := Classical.byContradiction fun u => h.c1405 a3 u a0
  have b11 : v 65 := Classical.byContradiction fun u => c1795 h u a2 b10 a1 a3 b9 a4
  have b12 : v 67 := Classical.byContradiction fun u => h.c1345 b11 u b10
  have b13 : v 66 := Classical.byContradiction fun u => h.c1333 b11 u a3
  have b14 : ¬v 76 := fun u => c1743 h b11 u b12 b10
  have b15 : v 122 := Classical.byContradiction fun u => h.c456 b6 b5 b4 b13 u
  have b16 : ¬v 78 := fun u => c1794 h b13 u b9
  have b17 : v 75 := Classical.byContradiction fun u => h.c1461 u b14 b16 b7 a4
  have b18 : ¬v 196 := fun u => c1720 h b17 b8 b16 a2 b15 u a4
  exact h.c1344 b11 b13 a3 b17 b18

private theorem c1813 : v 65 → v 75 → ¬v 78 → ¬v 50 → v 69 → ¬v 206 → False := by
  intro a0 a1 a2 a3 a4 a5
  have b0 : v 15 := Classical.byContradiction fun u => h.c1653 u
  have b1 : v 23 := Classical.byContradiction fun u => h.c1661 u
  have b2 : v 20 := Classical.byContradiction fun u => h.c1658 u
  have b3 : v 16 := Classical.byContradiction fun u => h.c1654 u
  have b4 : v 14 := Classical.byContradiction fun u => h.c1652 u
  have b5 : v 125 := Classical.byContradiction fun u => h.c492 b0 b3 b1 a4 u
  have b6 : v 66 := Classical.byContradiction fun u => h.c1333 a0 u a4
  have b7 : v 196 := Classical.byContradiction fun u => h.c1344 a0 b6 a4 a1 u
  have b8 : v 122 := Classical.byContradiction fun u => h.c456 b4 b3 b2 b6 u
  exact c1720 h a1 b5 a2 a3 b8 b7 a5

private theorem c1814 : v 59 → v 29 → v 69 → v 205 → ¬v 206 → v 209 → False := by
  intro a0 a1 a2 a3 a4 a5
  have b0 : ¬v 50 := fun u => c1788 h a1 u
  have b1 : ¬v 52 := fun u => c1778 h a1 u
  have b2 : ¬v 81 := fun u => c1755 h a0 u
  have b3 : ¬v 72 := fun u => c1812 h u a0 b0 a2 a4
  have b4 : v 84 := Classical.byContradiction fun u => c1780 h b1 u b3 a3
  have b5 : ¬v 78 := fun u => c1750 h b4 u a5
  have b6 : v 75 := Classical.byContradiction fun u => c1715 h u b5 b2 a4
  have b7 : ¬v 76 := fun u => c1718 h b5 u b6 a4
  have b8 : ¬v 65 := fun u => c1813 h u b6 b5 b0 a2 a4
  have b9 : ¬v 70 := fun u => h.c1350 b8 u b7
  have b10 : ¬v 67 := fun u => h.c1348 b8 u b7
  have b11 : ¬v 197 := fun u => c1717 h b7 u b8 b0
  exact h.c1353 b8 b10 b9 b7 b11

private theorem c1815 : ¬v 81 → ¬v 59 → ¬v 50 → v 69 → ¬v 206 → v 209 → v 210 → False := by
  intro a0 a1 a2 a3 a4 a5 a6
  have b0 : v 84 := Classical.byContradiction fun u => c1746 h u a1 a0 a6
  have b1 : ¬v 78 := fun u => c1750 h b0 u a5
  have b2 : v 75 := Classical.byContradiction fun u => c1715 h u b1 a0 a4
  have b3 : ¬v 76 := fun u => c1718 h b1 u b2 a4
  have b4 : ¬v 65 := fun u => c1813 h u b2 b1 a2 a3 a4
  have b5 : ¬v 70 := fun u => h.c1350 b4 u b3
  have b6 : ¬v 67 := fun u => h.c1348 b4 u b3
  have b7 : ¬v 197 := fun u => c1717 h b3 u b4 a2
  exact h.c1353 b4 b6 b5 b3 b7

private theorem c1816 : v 81 → v 69 → v 202 → False := by
  intro a0 a1 a2
  have b0 : v 23 := Classical.byContradiction fun u => h.c1661 u
  have b1 : v 26 := Classical.byContradiction fun u => h.c1664 u
  have b2 : v 16 := Classical.byContradiction fun u => h.c1654 u
  have b3 : v 24 := Classical.byContradiction fun u => h.c1662 u
  have b4 : v 17 := Classical.byContradiction fun u => h.c1655 u
  have b5 : v 15 := Classical.byContradiction fun u => h.c1653 u
  have b6 : v 125 := Classical.byContradiction fun u => h.c492 b5 b2 b0 a1 u
  have b7 : v 137 := Classical.byContradiction fun u => h.c636 b0 b3 b1 a0 u
  have b8 : v 72 := Classical.byContradiction fun u => h.c1409 a1 u a0
  have b9 : v 70 := Classical.byContradiction fun u => h.c1407 a1 u a0
  have b10 : v 128 := Classical.byContradiction fun u => h.c528 b2 b4 b1 b8 u
  have b11 : v 126 := Classical.byContradiction fun u => h.c504 b5 b4 b3 b9 u
  exact h.c1574 b6 b11 b10 b7 a2

private theorem c1817 : ¬v 59 → v 44 → ¬v 81 → v 69 → ¬v 206 → v 209 → v 210 → False := by
  intro a0 a1 a2 a3 a4 a5 a6
  have b0 : ¬v 51 := fun u => c1754 h a3 u
  have b1 : v 31 := Classical.byContradiction fun u => h.c786 u a1 a0
  have b2 : v 50 := Classical.byContradiction fun u => c1815 h a2 a0 u a3 a4 a5 a6
  have b3 : v 29 := Classical.byContradiction fun u => h.c688 u b1 b0
  exact c1788 h b3 b2

private theorem c1818 : ¬v 71 → ¬v 29 → ¬v 51 → False := by
  intro a0 a1 a2
  have b0 : ¬v 31 := fun u => h.c688 a1 u a2
  have b1 : ¬v 36 := fun u => h.c690 a1 u a2
  have b2 : v 142 := Classical.byContradiction fun u => h.c693 a1 b0 b1 a2 u
  have b3 : ¬v 54 := fun u => h.c1168 a2 u a0
  have b4 : ¬v 61 := fun u => h.c1170 a2 u a0
  have b5 : v 182 := Classical.byContradiction fun u => h.c1173 a2 b3 b4 a0 u
  have b6 : ¬v 39 := fun u => h.c928 b1 u a0
  have b7 : ¬v 46 := fun u => h.c930 b1 u a0
  have b8 : ¬v 34 := fun u => h.c724 a1 u b3
  have b9 : v 152 := Classical.byContradiction fun u => c1763 h b0 u b4
  have b10 : v 145 := Classical.byContradiction fun u => h.c729 a1 b8 b6 b3 u
  have b11 : v 162 := Classical.byContradiction fun u => h.c933 b1 b6 b7 a0 u
  exact h.c1589 b2 b10 b9 b11 b5

private theorem c1819 : v 73 → v 52 → False := by
  intro a0 a1
  have b0 : v 16 := Classical.byContradiction fun u => h.c1654 u
  have b1 : v 18 := Classical.byContradiction fun u => h.c1656 u
  have b2 : v 8 := Classical.byContradiction fun u => h.c1646 u
  have b3 : v 27 := Classical.byContradiction fun u => h.c1665 u
  have b4 : v 13 := Classical.byContradiction fun u => h.c1651 u
  have b5 : v 11 := Classical.byContradiction fun u => h.c1649 u
  have b6 : v 108 := Classical.byContradiction fun u => h.c288 b2 b5 b0 a1 u
  have b7 : v 129 := Classical.byContradiction fun u => h.c540 b0 b1 b3 a0 u
  have b8 : v 54 := Classical.byContradiction fun u => h.c1191 a1 u a0
  have b9 : v 63 := Classical.byContradiction fun u => h.c1193 a1 u a0
  have b10 : v 110 := Classical.byContradiction fun u => h.c312 b2 b4 b1 b8 u
  have b11 : v 119 := Classical.byContradiction fun u => h.c420 b5 b4 b3 b9 u
  have b12 : v 184 := Classical.byContradiction fun u => h.c1200 a1 b8 b9 a0 u
  exact h.c1556 b6 b10 b11 b7 b12

private theorem c1820 : v 44 → ¬v 81 → v 69 → ¬v 203 → v 205 → ¬v 206 → v 209 → v 210 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  have b0 : ¬v 51 := fun u => c1754 h a2 u
  have b1 : v 59 := Classical.byContradiction fun u => c1817 h u a0 a1 a2 a5 a6 a7
  have b2 : ¬v 29 := fun u => c1814 h b1 u a2 a4 a5 a6
  have b3 : v 52 := Classical.byContradiction fun u => c1809 h u b2 a0 b1 a2
  have b4 : v 71 := Classical.byContradiction fun u => c1818 h u b2 b0
  have b5 : ¬v 73 := fun u => c1819 h u b3
  have b6 : ¬v 82 := fun u => h.c1421 a2 b5 u
  exact h.c1427 a2 b4 b5 b6 a3

private theorem c1821 : v 65 → v 75 → ¬v 78 → v 69 → ¬v 206 → False := by
  intro a0 a1 a2 a3 a4
  have b0 : ¬v 51 := fun u => c1754 h a3 u
  have b1 : ¬v 50 := fun u => h.c1095 u b0 a0
  exact c1813 h a0 a1 a2 b1 a3 a4

private theorem c1822 : v 69 → ¬v 203 → v 202 → v 205 → ¬v 206 → v 209 → v 210 → False := by
  intro a0 a1 a2 a3 a4 a5 a6
  have b0 : ¬v 51 := fun u => c1754 h a0 u
  have b1 : ¬v 81 := fun u => c1816 h u a0 a2
  have b2 : ¬v 44 := fun u => c1820 h u b1 a0 a1 a3 a4 a5 a6
  have b3 : v 84 := Classical.byContradiction fun u => c1808 h b2 b1 u a6
  have b4 : ¬v 78 := fun u => c1750 h b3 u a5
  have b5 : v 75 := Classical.byContradiction fun u => c1715 h u b4 b1 a4
  have b6 : ¬v 76 := fun u => c1718 h b4 u b5 a4
  have b7 : ¬v 65 := fun u => c1821 h u b5 b4 a0 a4
  have b8 : ¬v 55 := fun u => h.c1100 b0 u b7
  have b9 : ¬v 70 := fun u => h.c1350 b7 u b6
  have b10 : ¬v 67 := fun u => h.c1348 b7 u b6
  have b11 : ¬v 57 := fun u => h.c1228 b8 u b6
  have b12 : ¬v 60 := fun u => h.c1230 b8 u b6
  have b13 : v 187 := Classical.byContradiction fun u => h.c1233 b8 b11 b12 b6 u
  have b14 : v 29 := Classical.byContradiction fun u => c1783 h u b0 b9
  have b15 : v 197 := Classical.byContradiction fun u => h.c1353 b7 b10 b9 b6 u
  have b16 : v 50 := Classical.byContradiction fun u => c1712 h u b11 b13 b12 b8 b9 b10 b7 b15
  exact c1788 h b14 b16

private theorem c1823 : ¬v 81 → ¬v 51 → ¬v 69 → v 202 → False := by
  intro a0 a1 a2 a3
  have b0 : ¬v 52 := fun u => h.c1144 a1 u a2
  have b1 : ¬v 59 := fun u => h.c1146 a1 u a2
  have b2 : v 180 := Classical.byContradiction fun u => h.c1149 a1 b0 b1 a2 u
  have b3 : ¬v 70 := fun u => h.c1408 a2 u a0
  have b4 : ¬v 72 := fun u => h.c1410 a2 u a0
  have b5 : ¬v 60 := fun u => h.c1288 b1 u a0
  have b6 : ¬v 62 := fun u => h.c1290 b1 u a0
  have b7 : ¬v 53 := fun u => h.c1156 a1 u b3
  have b8 : v 181 := Classical.byContradiction fun u => h.c1161 a1 b7 b5 b3 u
  have b9 : v 183 := Classical.byContradiction fun u => h.c1185 b0 b7 b6 b4 u
  have b10 : v 192 := Classical.byContradiction fun u => h.c1293 b1 b5 b6 a0 u
  exact h.c1624 b2 b8 b9 b10 a3

private theorem c1824 : ¬v 65 → ¬v 50 → v 72 → v 81 → ¬v 51 → ¬v 69 → ¬v 206 → False := by
  intro a0 a1 a2 a3 a4 a5 a6
  have b0 : ¬v 52 := fun u => h.c1144 a4 u a5
  have b1 : ¬v 59 := fun u => h.c1146 a4 u a5
  have b2 : v 180 := Classical.byContradiction fun u => h.c1149 a4 b0 b1 a5 u
  have b3 : ¬v 66 := fun u => h.c1334 a0 u a5
  have b4 : ¬v 55 := fun u => h.c1100 a4 u a0
  have b5 : v 78 := Classical.byContradiction fun u => h.c1374 b3 a2 u
  have b6 : ¬v 56 := fun u => h.c1112 b0 u b3
  have b7 : ¬v 75 := fun u => c1694 h u b5 a3 a6
  have b8 : v 196 := Classical.byContradiction fun u => h.c1341 a0 b3 a5 b7 u
  have b9 : v 186 := Classical.byContradiction fun u => h.c1221 b4 b6 b1 b7 u
  exact c1744 h a1 b9 a0 b2 b0 a4 b3 b8

private theorem c1825 : v 56 → v 196 → v 66 → ¬v 75 → v 65 → ¬v 50 → v 180 → ¬v 59 → ¬v 52 → ¬v 51 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  have b0 : v 55 := Classical.byContradiction fun u => h.c1214 u a0 a7
  have b1 : v 176 := Classical.byContradiction fun u => h.c1102 a5 a9 b0 a4 u
  exact c1722 h a0 b1 b0 a6 a7 a8 a3 a2 a1

private theorem c1826 : ¬v 70 → v 72 → ¬v 84 → v 81 → ¬v 51 → ¬v 69 → ¬v 206 → v 209 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  have b0 : ¬v 52 := fun u => h.c1144 a4 u a5
  have b1 : ¬v 59 := fun u => h.c1146 a4 u a5
  have b2 : v 180 := Classical.byContradiction fun u => h.c1149 a4 b0 b1 a5 u
  have b3 : v 29 := Classical.byContradiction fun u => c1783 h u a4 a0
  have b4 : ¬v 50 := fun u => c1788 h b3 u
  have b5 : v 65 := Classical.byContradiction fun u => c1824 h u b4 a1 a3 a4 a5 a6
  have b6 : ¬v 75 := fun u => h.c1337 b5 a5 u
  have b7 : ¬v 76 := fun u => h.c1349 b5 a0 u
  have b8 : ¬v 78 := fun u => h.c1462 b6 b7 u a3 a6
  have b9 : v 66 := Classical.byContradiction fun u => h.c1374 u a1 b8
  have b10 : ¬v 79 := fun u => h.c1492 b8 u a2
  have b11 : ¬v 80 := fun u => h.c1494 b8 u a2
  have b12 : v 196 := Classical.byContradiction fun u => h.c1343 b5 b9 a5 b6 u
  have b13 : ¬v 57 := fun u => c1728 h u b2 b1 b0 a4 b5 b6 b8 b9 b12
  have b14 : ¬v 56 := fun u => c1825 h u b12 b9 b6 b5 b4 b2 b1 b0 a4
  have b15 : ¬v 64 := fun u => h.c1278 b13 u b11
  exact c1731 h b15 a2 b10 b14 b13 b8 a7

private theorem c1827 : ¬v 51 → ¬v 69 → v 202 → v 205 → ¬v 206 → v 209 → v 210 → False := by
  intro a0 a1 a2 a3 a4 a5 a6
  have b0 : ¬v 52 := fun u => h.c1144 a0 u a1
  have b1 : ¬v 59 := fun u => h.c1146 a0 u a1
  have b2 : v 180 := Classical.byContradiction fun u => h.c1149 a0 b0 b1 a1 u
  have b3 : v 81 := Classical.byContradiction fun u => c1823 h u a0 a1 a2
  have b4 : ¬v 84 := fun u => c1735 h u b3 a6
  have b5 : v 72 := Classical.byContradiction fun u => c1780 h b0 b4 u a3
  have b6 : v 70 := Classical.byContradiction fun u => c1826 h u b5 b4 b3 a0 a1 a4 a5
  have b7 : v 50 := Classical.byContradiction fun u => c1799 h u b6 a1 b3 b4 b5 a4 a5
  have b8 : ¬v 29 := fun u => c1788 h u b7
  have b9 : ¬v 31 := fun u => h.c688 b8 u a0
  have b10 : ¬v 36 := fun u => h.c690 b8 u a0
  have b11 : ¬v 32 := fun u => h.c700 b8 u b0
  have b12 : ¬v 37 := fun u => h.c702 b8 u b0
  have b13 : v 142 := Classical.byContradiction fun u => h.c693 b8 b9 b10 a0 u
  have b14 : ¬v 44 := fun u => h.c786 b9 u b1
  have b15 : v 143 := Classical.byContradiction fun u => h.c705 b8 b11 b12 b0 u
  have b16 : v 160 := Classical.byContradiction fun u => h.c909 b10 b12 b14 a1 u
  have b17 : v 150 := Classical.byContradiction fun u => h.c789 b9 b11 b14 b1 u
  exact h.c1587 b13 b15 b17 b16 b2

private theorem c1828 : ¬v 83 → ¬v 49 → ¬v 36 → ¬v 70 → v 204 → False := by
  intro a0 a1 a2 a3 a4
  have b0 : ¬v 45 := fun u => h.c918 a2 u a3
  have b1 : ¬v 46 := fun u => h.c1070 b0 u a1
  have b2 : ¬v 38 := fun u => h.c916 a2 u a3
  have b3 : ¬v 39 := fun u => h.c962 b2 u a1
  have b4 : v 161 := Classical.byContradiction fun u => h.c921 a2 b2 b0 a3 u
  have b5 : ¬v 71 := fun u => h.c1432 a3 u a0
  have b6 : ¬v 74 := fun u => h.c1434 a3 u a0
  have b7 : v 174 := Classical.byContradiction fun u => h.c1077 b0 b1 a1 a0 u
  have b8 : v 162 := Classical.byContradiction fun u => h.c933 a2 b3 b1 b5 u
  have b9 : v 165 := Classical.byContradiction fun u => h.c969 b2 b3 a1 b6 u
  exact h.c1611 b4 b8 b9 b7 a4

private theorem c1829 : v 83 → v 76 → v 208 → False := by
  intro a0 a1 a2
  have b0 : v 24 := Classical.byContradiction fun u => h.c1662 u
  have b1 : v 25 := Classical.byContradiction fun u => h.c1663 u
  have b2 : v 19 := Classical.byContradiction fun u => h.c1657 u
  have b3 : v 28 := Classical.byContradiction fun u => h.c1666 u
  have b4 : v 22 := Classical.byContradiction fun u => h.c1660 u
  have b5 : v 21 := Classical.byContradiction fun u => h.c1659 u
  have b6 : v 132 := Classical.byContradiction fun u => h.c576 b2 b5 b0 a1 u
  have b7 : v 139 := Classical.byContradiction fun u => h.c660 b0 b1 b3 a0 u
  have b8 : v 77 := Classical.byContradiction fun u => h.c1479 a1 u a0
  have b9 : v 80 := Classical.byContradiction fun u => h.c1481 a1 u a0
  have b10 : v 133 := Classical.byContradiction fun u => h.c588 b2 b4 b1 b8 u
  have b11 : v 136 := Classical.byContradiction fun u => h.c624 b5 b4 b3 b9 u
  exact h.c1580 b6 b10 b11 b7 a2

private theorem c1830 : ¬v 36 → ¬v 83 → ¬v 70 → v 204 → False := by
  intro a0 a1 a2 a3
  have b0 : ¬v 45 := fun u => h.c918 a0 u a2
  have b1 : ¬v 49 := fun u => h.c1074 b0 u a1
  exact c1828 h a1 b1 a0 a2 a3

private theorem c1832 : ¬v 73 → ¬v 34 → ¬v 29 → ¬v 52 → False := by
  intro a0 a1 a2 a3
  have b0 : ¬v 32 := fun u => h.c700 a2 u a3
  have b1 : ¬v 37 := fun u => h.c702 a2 u a3
  have b2 : v 143 := Classical.byContradiction fun u => h.c705 a2 b0 b1 a3 u
  have b3 : ¬v 54 := fun u => h.c1192 a3 u a0
  have b4 : ¬v 63 := fun u => h.c1194 a3 u a0
  have b5 : v 184 := Classical.byContradiction fun u => h.c1197 a3 b3 b4 a0 u
  have b6 : ¬v 48 := fun u => h.c954 b1 u a0
  have b7 : ¬v 39 := fun u => h.c952 b1 u a0
  have b8 : v 164 := Classical.byContradiction fun u => h.c957 b1 b7 b6 a0 u
  have b9 : v 145 := Classical.byContradiction fun u => h.c729 a2 a1 b7 b3 u
  have b10 : v 154 := Classical.byContradiction fun u => h.c837 b0 a1 b6 b4 u
  exact h.c1591 b2 b9 b10 b8 b5

private theorem c1833 : v 73 → ¬v 71 → ¬v 69 → ¬v 203 → False := by
  intro a0 a1 a2 a3
  have b0 : v 82 := Classical.byContradiction fun u => h.c1422 a2 a0 u
  exact h.c1426 a2 a1 a0 b0 a3

private theorem c1835 : ¬v 73 → ¬v 29 → ¬v 52 → False := by
  intro a0 a1 a2
  have b0 : ¬v 54 := fun u => h.c1192 a2 u a0
  have b1 : v 34 := Classical.byContradiction fun u => c1832 h a0 u a1 a2
  exact h.c724 a1 b1 b0

private theorem c1836 : v 71 → v 51 → False := by
  intro a0 a1
  have b0 : v 15 := Classical.byContradiction fun u => h.c1653 u
  have b1 : v 18 := Classical.byContradiction fun u => h.c1656 u
  have b2 : v 8 := Classical.byContradiction fun u => h.c1646 u
  have b3 : v 25 := Classical.byContradiction fun u => h.c1663 u
  have b4 : v 13 := Classical.byContradiction fun u => h.c1651 u
  have b5 : v 10 := Classical.byContradiction fun u => h.c1648 u
  have b6 : v 107 := Classical.byContradiction fun u => h.c276 b2 b5 b0 a1 u
  have b7 : v 127 := Classical.byContradiction fun u => h.c516 b0 b1 b3 a0 u
  have b8 : v 54 := Classical.byContradiction fun u => h.c1167 a1 u a0
  have b9 : v 61 := Classical.byContradiction fun u => h.c1169 a1 u a0
  have b10 : v 110 := Classical.byContradiction fun u => h.c312 b2 b4 b1 b8 u
  have b11 : v 117 := Classical.byContradiction fun u => h.c396 b5 b4 b3 b9 u
  have b12 : v 182 := Classical.byContradiction fun u => h.c1176 a1 b8 b9 a0 u
  exact h.c1554 b6 b10 b11 b7 b12

private theorem c1837 : v 29 → v 51 → False := by
  intro a0 a1
  have b0 : v 8 := Classical.byContradiction fun u => h.c1646 u
  have b1 : v 10 := Classical.byContradiction fun u => h.c1648 u
  have b2 : v 1 := Classical.byContradiction fun u => h.c1639 u
  have b3 : v 15 := Classical.byContradiction fun u => h.c1653 u
  have b4 : v 4 := Classical.byContradiction fun u => h.c1642 u
  have b5 : v 2 := Classical.byContradiction fun u => h.c1640 u
  have b6 : v 107 := Classical.byContradiction fun u => h.c276 b0 b1 b3 a1 u
  have b7 : v 85 := Classical.byContradiction fun u => h.c12 b2 b5 b0 a0 u
  have b8 : v 31 := Classical.byContradiction fun u => h.c687 a0 u a1
  have b9 : v 36 := Classical.byContradiction fun u => h.c689 a0 u a1
  have b10 : v 142 := Classical.byContradiction fun u => h.c696 a0 b8 b9 a1 u
  have b11 : v 87 := Classical.byContradiction fun u => h.c36 b2 b4 b1 b8 u
  have b12 : v 92 := Classical.byContradiction fun u => h.c96 b5 b4 b3 b9 u
  exact h.c1514 b7 b11 b12 b6 b10

private theorem c1838 : ¬v 50 → ¬v 77 → ¬v 80 → ¬v 76 → ¬v 74 → v 51 → v 204 → v 208 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  have b0 : ¬v 29 := fun u => c1837 h u a5
  have b1 : ¬v 71 := fun u => c1836 h u a5
  have b2 : ¬v 70 := fun u => c1727 h a5 u
  have b3 : v 65 := Classical.byContradiction fun u => h.c1096 a0 a5 u
  have b4 : v 68 := Classical.byContradiction fun u => c1776 h b0 u a0
  have b5 : v 67 := Classical.byContradiction fun u => h.c1394 u b4 a4
  have b6 : v 198 := Classical.byContradiction fun u => h.c1367 b3 b4 b1 a1 u
  have b7 : v 201 := Classical.byContradiction fun u => h.c1403 b5 b4 a4 a2 u
  have b8 : v 197 := Classical.byContradiction fun u => h.c1355 b3 b5 b2 a3 u
  exact h.c1635 b8 b6 b7 a6 a7

private theorem c1839 : v 81 → v 204 → v 205 → ¬v 206 → v 208 → v 209 → v 210 → False := by
  intro a0 a1 a2 a3 a4 a5 a6
  have b0 : v 202 := Classical.byContradiction fun u => c1811 h u a1 a6 a2 a3 a4 a5
  have b1 : ¬v 203 := fun u => h.c1637 b0 u a1 a2 a6
  have b2 : ¬v 69 := fun u => c1822 h u b1 b0 a2 a3 a5 a6
  have b3 : v 51 := Classical.byContradiction fun u => c1827 h u b2 b0 a2 a3 a5 a6
  have b4 : ¬v 71 := fun u => c1836 h u b3
  have b5 : ¬v 73 := fun u => c1833 h u b4 b2 b1
  have b6 : ¬v 29 := fun u => c1837 h u b3
  have b7 : v 52 := Classical.byContradiction fun u => c1835 h b5 b6 u
  have b8 : ¬v 72 := fun u => c1810 h b7 u
  have b9 : ¬v 70 := fun u => c1727 h b3 u
  have b10 : ¬v 84 := fun u => c1735 h u a0 a6
  have b11 : ¬v 74 := fun u => h.c1448 b5 u b10
  have b12 : v 200 := Classical.byContradiction fun u => c1781 h a0 b7 b10 b8 u a3
  have b13 : ¬v 78 := fun u => c1802 h u b7 a3 a0 b2 b9 b8
  have b14 : ¬v 75 := fun u => h.c1457 u b13 a0
  have b15 : ¬v 76 := fun u => h.c1459 u b13 a0
  have b16 : ¬v 79 := fun u => h.c1492 b13 u b10
  have b17 : ¬v 80 := fun u => h.c1494 b13 u b10
  have b18 : ¬v 77 := fun u => h.c1466 b14 u b16
  have b19 : v 50 := Classical.byContradiction fun u => c1838 h u b18 b17 b15 b11 b3 a1 a4
  have b20 : ¬v 66 := fun u => c1713 h b19 u
  have b21 : ¬v 67 := fun u => c1748 h b19 u
  have b22 : v 201 := Classical.byContradiction fun u => c1806 h b17 b19 u
  have b23 : v 199 := Classical.byContradiction fun u => h.c1377 b20 b21 b8 b13 u
  exact h.c1636 b23 b12 b22 a2 a5

private theorem c1840 : v 204 → v 205 → v 207 → v 208 → v 209 → v 210 → False := by
  intro a0 a1 a2 a3 a4 a5
  have b0 : v 23 := Classical.byContradiction fun u => h.c1661 u
  have b1 : v 25 := Classical.byContradiction fun u => h.c1663 u
  have b2 : v 19 := Classical.byContradiction fun u => h.c1657 u
  have b3 : v 27 := Classical.byContradiction fun u => h.c1665 u
  have b4 : v 22 := Classical.byContradiction fun u => h.c1660 u
  have b5 : v 20 := Classical.byContradiction fun u => h.c1658 u
  have b6 : ¬v 206 := fun u => h.c1638 u a2 a3 a4 a5
  have b7 : v 202 := Classical.byContradiction fun u => c1811 h u a0 a5 a1 b6 a3 a4
  have b8 : ¬v 203 := fun u => h.c1637 b7 u a0 a1 a5
  have b9 : ¬v 69 := fun u => c1822 h u b8 b7 a1 b6 a4 a5
  have b10 : v 51 := Classical.byContradiction fun u => c1827 h u b9 b7 a1 b6 a4 a5
  have b11 : ¬v 71 := fun u => c1836 h u b10
  have b12 : ¬v 73 := fun u => c1833 h u b11 b9 b8
  have b13 : v 82 := Classical.byContradiction fun u => h.c1425 b9 b11 b12 u b8
  have b14 : v 138 := Classical.byContradiction fun u => h.c648 b0 b1 b3 b13 u
  have b15 : ¬v 81 := fun u => c1839 h u a0 a1 b6 a3 a4 a5
  have b16 : v 83 := Classical.byContradiction fun u => h.c1502 b15 b13 u
  have b17 : v 84 := Classical.byContradiction fun u => h.c1504 b15 b13 u
  have b18 : ¬v 76 := fun u => c1829 h b16 u a3
  have b19 : ¬v 78 := fun u => c1750 h b17 u a4
  have b20 : v 75 := Classical.byContradiction fun u => h.c1461 u b18 b19 b15 b6
  have b21 : v 131 := Classical.byContradiction fun u => h.c564 b2 b5 b0 b20 u
  have b22 : v 77 := Classical.byContradiction fun u => h.c1467 b20 u b13
  have b23 : v 79 := Classical.byContradiction fun u => h.c1469 b20 u b13
  have b24 : v 133 := Classical.byContradiction fun u => h.c588 b2 b4 b1 b22 u
  have b25 : v 135 := Classical.byContradiction fun u => h.c612 b5 b4 b3 b23 u
  exact h.c1579 b21 b24 b25 b14 a2

private theorem c1841 : v 53 → v 192 → v 180 → ¬v 62 → ¬v 60 → v 202 → v 52 → v 51 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  have b0 : ¬v 72 := fun u => c1810 h a6 u
  have b1 : ¬v 70 := fun u => c1727 h a7 u
  have b2 : v 183 := Classical.byContradiction fun u => h.c1187 a6 a0 a3 b0 u
  have b3 : v 181 := Classical.byContradiction fun u => h.c1163 a7 a0 a4 b1 u
  exact h.c1624 a2 b3 b2 a1 a5

private theorem c1842 : ¬v 38 → ¬v 53 → ¬v 33 → ¬v 54 → ¬v 74 → ¬v 29 → False := by
  intro a0 a1 a2 a3 a4 a5
  have b0 : ¬v 64 := fun u => h.c1208 a3 u a4
  have b1 : v 185 := Classical.byContradiction fun u => h.c1209 a1 a3 b0 a4 u
  have b2 : ¬v 34 := fun u => h.c724 a5 u a3
  have b3 : ¬v 49 := fun u => h.c848 b2 u b0
  have b4 : v 155 := Classical.byContradiction fun u => h.c849 a2 b2 b3 b0 u
  have b5 : ¬v 39 := fun u => h.c726 a5 u a3
  have b6 : v 145 := Classical.byContradiction fun u => h.c729 a5 b2 b5 a3 u
  have b7 : v 165 := Classical.byContradiction fun u => h.c969 a0 b5 b3 a4 u
  have b8 : v 144 := Classical.byContradiction fun u => h.c717 a5 a2 a0 a1 u
  exact h.c1592 b8 b6 b4 b7 b1

private theorem c1843 : ¬v 53 → ¬v 33 → ¬v 29 → ¬v 54 → ¬v 74 → False := by
  intro a0 a1 a2 a3 a4
  have b0 : v 38 := Classical.byContradiction fun u => c1842 h u a0 a1 a3 a4 a2
  exact h.c714 a2 b0 a0

private theorem c1844 : v 53 → v 177 → v 189 → ¬v 57 → ¬v 62 → v 199 → v 50 → ¬v 67 → v 52 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  have b0 : ¬v 72 := fun u => c1810 h a8 u
  have b1 : v 183 := Classical.byContradiction fun u => h.c1187 a8 a0 a4 b0 u
  have b2 : v 178 := Classical.byContradiction fun u => h.c1127 a6 a0 a3 a7 u
  exact h.c1621 a1 b2 b1 a2 a5

private theorem c1847 : v 59 → v 31 → False := by
  intro a0 a1
  have b0 : v 10 := Classical.byContradiction fun u => h.c1648 u
  have b1 : v 23 := Classical.byContradiction fun u => h.c1661 u
  have b2 : v 4 := Classical.byContradiction fun u => h.c1642 u
  have b3 : v 11 := Classical.byContradiction fun u => h.c1649 u
  have b4 : v 5 := Classical.byContradiction fun u => h.c1643 u
  have b5 : v 1 := Classical.byContradiction fun u => h.c1639 u
  have b6 : v 87 := Classical.byContradiction fun u => h.c36 b5 b2 b0 a1 u
  have b7 : v 115 := Classical.byContradiction fun u => h.c372 b0 b3 b1 a0 u
  have b8 : v 44 := Classical.byContradiction fun u => h.c785 a1 u a0
  have b9 : v 32 := Classical.byContradiction fun u => h.c783 a1 u a0
  have b10 : v 100 := Classical.byContradiction fun u => h.c192 b2 b4 b1 b8 u
  have b11 : v 88 := Classical.byContradiction fun u => h.c48 b5 b4 b3 b9 u
  have b12 : v 150 := Classical.byContradiction fun u => h.c792 a1 b9 b8 a0 u
  exact h.c1522 b6 b11 b10 b7 b12

private theorem c1848 : ¬v 59 → v 53 → ¬v 81 → v 52 → v 51 → ¬v 69 → False := by
  intro a0 a1 a2 a3 a4 a5
  have b0 : v 202 := Classical.byContradiction fun u => c1696 h a5 a2 u
  have b1 : v 180 := Classical.byContradiction fun u => h.c1151 a4 a3 a0 a5 u
  have b2 : ¬v 60 := fun u => h.c1288 a0 u a2
  have b3 : ¬v 62 := fun u => h.c1290 a0 u a2
  have b4 : v 192 := Classical.byContradiction fun u => h.c1293 a0 b2 b3 a2 u
  exact c1841 h a1 b4 b1 b3 b2 b0 a3 a4

private theorem c1849 : v 32 → v 63 → False := by
  intro a0 a1
  have b0 : v 11 := Classical.byContradiction fun u => h.c1649 u
  have b1 : v 13 := Classical.byContradiction fun u => h.c1651 u
  have b2 : v 1 := Classical.byContradiction fun u => h.c1639 u
  have b3 : v 27 := Classical.byContradiction fun u => h.c1665 u
  have b4 : v 7 := Classical.byContradiction fun u => h.c1645 u
  have b5 : v 5 := Classical.byContradiction fun u => h.c1643 u
  have b6 : v 119 := Classical.byContradiction fun u => h.c420 b0 b1 b3 a1 u
  have b7 : v 88 := Classical.byContradiction fun u => h.c48 b2 b5 b0 a0 u
  have b8 : v 34 := Classical.byContradiction fun u => h.c831 a0 u a1
  have b9 : v 48 := Classical.byContradiction fun u => h.c833 a0 u a1
  have b10 : v 90 := Classical.byContradiction fun u => h.c72 b2 b4 b1 b8 u
  have b11 : v 104 := Classical.byContradiction fun u => h.c240 b5 b4 b3 b9 u
  have b12 : v 154 := Classical.byContradiction fun u => h.c840 a0 b8 b9 a1 u
  exact h.c1526 b7 b10 b11 b6 b12

private theorem c1853 : ¬v 56 → ¬v 62 → v 53 → ¬v 66 → ¬v 78 → v 52 → False := by
  intro a0 a1 a2 a3 a4 a5
  have b0 : ¬v 72 := fun u => c1810 h a5 u
  have b1 : ¬v 67 := fun u => h.c1370 a3 u b0
  have b2 : v 199 := Classical.byContradiction fun u => h.c1377 a3 b1 b0 a4 u
  have b3 : v 50 := Classical.byContradiction fun u => h.c1108 u a5 a3
  have b4 : ¬v 57 := fun u => h.c1252 a0 u a4
  have b5 : v 189 := Classical.byContradiction fun u => h.c1257 a0 b4 a1 a4 u
  have b6 : v 177 := Classical.byContradiction fun u => h.c1115 b3 a5 a0 a3 u
  exact c1844 h a2 b6 b5 b4 a1 b2 b3 b1 a5

private theorem c1855 : v 62 → v 84 → False := by
  intro a0 a1
  have b0 : v 26 := Classical.byContradiction fun u => h.c1664 u
  have b1 : v 27 := Classical.byContradiction fun u => h.c1665 u
  have b2 : v 11 := Classical.byContradiction fun u => h.c1649 u
  have b3 : v 28 := Classical.byContradiction fun u => h.c1666 u
  have b4 : v 13 := Classical.byContradiction fun u => h.c1651 u
  have b5 : v 12 := Classical.byContradiction fun u => h.c1650 u
  have b6 : v 140 := Classical.byContradiction fun u => h.c672 b0 b1 b3 a1 u
  have b7 : v 63 := Classical.byContradiction fun u => h.c1323 a0 u a1
  have b8 : v 64 := Classical.byContradiction fun u => h.c1325 a0 u a1
  have b9 : v 118 := Classical.byContradiction fun u => h.c408 b2 b5 b0 a0 u
  have b10 : v 119 := Classical.byContradiction fun u => h.c420 b2 b4 b1 b7 u
  have b11 : v 120 := Classical.byContradiction fun u => h.c432 b5 b4 b3 b8 u
  have b12 : v 195 := Classical.byContradiction fun u => h.c1332 a0 b7 b8 a1 u
  exact h.c1567 b9 b10 b11 b6 b12

private theorem c1857 : v 55 → v 56 → v 59 → v 75 → False := by
  intro a0 a1 a2 a3
  have b0 : v 23 := Classical.byContradiction fun u => h.c1661 u
  have b1 : v 11 := Classical.byContradiction fun u => h.c1649 u
  have b2 : v 20 := Classical.byContradiction fun u => h.c1658 u
  have b3 : v 19 := Classical.byContradiction fun u => h.c1657 u
  have b4 : v 10 := Classical.byContradiction fun u => h.c1648 u
  have b5 : v 9 := Classical.byContradiction fun u => h.c1647 u
  have b6 : v 112 := Classical.byContradiction fun u => h.c336 b5 b1 b2 a1 u
  have b7 : v 115 := Classical.byContradiction fun u => h.c372 b4 b1 b0 a2 u
  have b8 : v 131 := Classical.byContradiction fun u => h.c564 b3 b2 b0 a3 u
  have b9 : v 111 := Classical.byContradiction fun u => h.c324 b5 b4 b3 a0 u
  have b10 : v 186 := Classical.byContradiction fun u => h.c1224 a0 a1 a2 a3 u
  exact h.c1558 b9 b6 b7 b8 b10

private theorem c1858 : ¬v 57 → v 176 → ¬v 55 → v 53 → v 197 → v 50 → ¬v 67 → ¬v 76 → v 51 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  have b0 : ¬v 70 := fun u => c1727 h a8 u
  have b1 : ¬v 60 := fun u => h.c1232 a0 u a7
  have b2 : v 178 := Classical.byContradiction fun u => h.c1127 a5 a3 a0 a6 u
  have b3 : v 181 := Classical.byContradiction fun u => h.c1163 a8 a3 b1 b0 u
  have b4 : v 187 := Classical.byContradiction fun u => h.c1233 a2 a0 b1 a7 u
  exact h.c1619 a1 b2 b3 b4 a4

private theorem c1859 : v 176 → ¬v 55 → v 51 → v 53 → v 197 → v 50 → ¬v 67 → ¬v 76 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  have b0 : v 57 := Classical.byContradiction fun u => c1858 h u a0 a1 a3 a4 a5 a6 a7 a2
  exact h.c1228 a1 b0 a7

private theorem c1860 : v 53 → ¬v 62 → v 75 → ¬v 81 → ¬v 76 → v 52 → v 51 → ¬v 69 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  have b0 : ¬v 72 := fun u => c1810 h a5 u
  have b1 : ¬v 66 := fun u => h.c1339 u a7 a2
  have b2 : ¬v 67 := fun u => h.c1370 b1 u b0
  have b3 : ¬v 70 := fun u => c1727 h a6 u
  have b4 : ¬v 65 := fun u => h.c1337 u a7 a2
  have b5 : v 197 := Classical.byContradiction fun u => h.c1353 b4 b2 b3 a4 u
  have b6 : v 50 := Classical.byContradiction fun u => h.c1108 u a5 b1
  have b7 : ¬v 78 := fun u => h.c1460 a4 u a3
  have b8 : v 59 := Classical.byContradiction fun u => c1848 h u a0 a3 a5 a6 a7
  have b9 : v 56 := Classical.byContradiction fun u => c1853 h u a1 a0 b1 b7 a5
  have b10 : ¬v 55 := fun u => c1857 h u b9 b8 a2
  have b11 : v 176 := Classical.byContradiction fun u => h.c1103 b6 a6 b10 b4 u
  exact c1859 h b11 b10 a6 a0 b5 b6 b2 a4

private theorem c1861 : ¬v 74 → ¬v 53 → ¬v 29 → False := by
  intro a0 a1 a2
  have b0 : ¬v 33 := fun u => h.c712 a2 u a1
  have b1 : ¬v 54 := fun u => h.c1204 a1 u a0
  exact c1843 h a1 b0 a2 b1 a0

private theorem c1862 : v 74 → ¬v 70 → ¬v 71 → ¬v 204 → False := by
  intro a0 a1 a2 a3
  have b0 : v 83 := Classical.byContradiction fun u => h.c1434 a1 a0 u
  exact h.c1438 a1 a2 a0 b0 a3

private theorem c1863 : ¬v 81 → ¬v 76 → v 53 → v 83 → v 52 → v 51 → ¬v 69 → ¬v 206 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  have b0 : ¬v 78 := fun u => h.c1460 a1 u a0
  have b1 : v 75 := Classical.byContradiction fun u => h.c1461 u a1 b0 a0 a7
  have b2 : v 84 := Classical.byContradiction fun u => h.c1506 a0 a3 u
  have b3 : v 62 := Classical.byContradiction fun u => c1860 h a2 u b1 a0 a1 a4 a5 a6
  exact c1855 h b3 b2

private theorem c1864 : ¬v 66 → ¬v 80 → v 200 → ¬v 78 → ¬v 74 → ¬v 72 → ¬v 73 → v 205 → v 209 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  have b0 : ¬v 67 := fun u => h.c1370 a0 u a5
  have b1 : v 199 := Classical.byContradiction fun u => h.c1377 a0 b0 a5 a3 u
  have b2 : ¬v 68 := fun u => h.c1382 a0 u a6
  have b3 : v 201 := Classical.byContradiction fun u => h.c1401 b0 b2 a4 a1 u
  exact h.c1636 b1 a2 b3 a7 a8

private theorem c1865 : v 81 → ¬v 74 → ¬v 29 → ¬v 70 → ¬v 69 → ¬v 73 → v 205 → ¬v 206 → v 209 → v 210 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  have b0 : v 53 := Classical.byContradiction fun u => c1861 h a1 u a2
  have b1 : v 52 := Classical.byContradiction fun u => c1835 h a5 a2 u
  have b2 : ¬v 72 := fun u => c1810 h b1 u
  have b3 : ¬v 84 := fun u => c1735 h u a0 a9
  have b4 : ¬v 78 := fun u => c1802 h u b1 a7 a0 a4 a3 b2
  have b5 : v 200 := Classical.byContradiction fun u => c1781 h a0 b1 b3 b2 u a7
  have b6 : ¬v 80 := fun u => h.c1494 b4 u b3
  have b7 : v 66 := Classical.byContradiction fun u => c1864 h u b6 b5 b4 a1 b2 a5 a6 a8
  have b8 : ¬v 50 := fun u => c1713 h u b7
  have b9 : v 68 := Classical.byContradiction fun u => c1776 h a2 u b8
  have b10 : v 67 := Classical.byContradiction fun u => h.c1120 b8 b0 u
  have b11 : v 201 := Classical.byContradiction fun u => h.c1403 b10 b9 a1 b6 u
  have b12 : v 199 := Classical.byContradiction fun u => h.c1379 b7 b10 b2 b4 u
  exact h.c1636 b12 b5 b11 a6 a8

private theorem c1866 : v 51 → ¬v 69 → ¬v 73 → ¬v 204 → v 205 → ¬v 206 → v 208 → v 209 → v 210 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  have b0 : ¬v 71 := fun u => h.c1418 a1 u a2
  have b1 : ¬v 70 := fun u => c1727 h a0 u
  have b2 : ¬v 29 := fun u => c1837 h u a0
  have b3 : v 52 := Classical.byContradiction fun u => c1835 h a2 b2 u
  have b4 : ¬v 74 := fun u => c1862 h u b1 b0 a3
  have b5 : v 83 := Classical.byContradiction fun u => h.c1437 b1 b0 b4 u a3
  have b6 : v 53 := Classical.byContradiction fun u => c1861 h b4 u b2
  have b7 : ¬v 81 := fun u => c1865 h u b4 b2 b1 a1 a2 a4 a5 a7 a8
  have b8 : ¬v 76 := fun u => c1829 h b5 u a6
  exact c1863 h b7 b8 b6 b5 b3 a0 a1 a5

private theorem c1867 : ¬v 69 → ¬v 73 → v 210 → ¬v 204 → v 205 → ¬v 206 → v 208 → v 209 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  have b0 : ¬v 51 := fun u => c1866 h u a0 a1 a3 a4 a5 a6 a7 a2
  have b1 : ¬v 52 := fun u => h.c1144 b0 u a0
  have b2 : ¬v 202 := fun u => c1827 h b0 a0 u a4 a5 a7 a2
  have b3 : v 81 := Classical.byContradiction fun u => c1696 h a0 u b2
  have b4 : ¬v 84 := fun u => c1735 h u b3 a2
  have b5 : ¬v 72 := fun u => c1801 h u b4 a0 b2 a5 a7
  exact c1780 h b1 b4 b5 a4

private theorem c1868 : v 81 → v 69 → False := by
  intro a0 a1
  have b0 : v 72 := Classical.byContradiction fun u => h.c1409 a1 u a0
  have b1 : ¬v 202 := fun u => c1816 h a0 a1 u
  exact c1797 h a1 a0 b0 b1

private theorem c1870 : v 29 → v 69 → v 205 → ¬v 206 → v 209 → v 210 → False := by
  intro a0 a1 a2 a3 a4 a5
  have b0 : ¬v 81 := fun u => c1868 h u a1
  have b1 : ¬v 50 := fun u => c1788 h a0 u
  have b2 : ¬v 59 := fun u => c1814 h u a0 a1 a2 a3 a4
  exact c1815 h b0 b2 b1 a1 a3 a4 a5

private theorem c1871 : ¬v 78 → v 70 → v 69 → ¬v 206 → False := by
  intro a0 a1 a2 a3
  have b0 : ¬v 81 := fun u => c1868 h u a2
  have b1 : v 75 := Classical.byContradiction fun u => c1715 h u a0 b0 a3
  have b2 : ¬v 76 := fun u => c1718 h a0 u b1 a3
  have b3 : ¬v 65 := fun u => c1821 h u b1 a0 a2 a3
  exact h.c1350 b3 a1 b2

private theorem c1872 : ¬v 73 → ¬v 204 → v 210 → v 209 → v 205 → ¬v 206 → v 208 → False := by
  intro a0 a1 a2 a3 a4 a5 a6
  have b0 : v 69 := Classical.byContradiction fun u => c1867 h u a0 a2 a1 a4 a5 a6 a3
  have b1 : ¬v 51 := fun u => c1754 h b0 u
  have b2 : ¬v 81 := fun u => c1868 h u b0
  have b3 : ¬v 29 := fun u => c1870 h u b0 a4 a5 a3 a2
  have b4 : v 70 := Classical.byContradiction fun u => c1783 h b3 b1 u
  have b5 : v 71 := Classical.byContradiction fun u => c1818 h u b3 b1
  have b6 : v 78 := Classical.byContradiction fun u => c1871 h u b4 b0 a5
  have b7 : v 76 := Classical.byContradiction fun u => h.c1460 u b6 b2
  have b8 : ¬v 84 := fun u => c1750 h u b6 a3
  have b9 : ¬v 83 := fun u => c1829 h u b7 a6
  have b10 : ¬v 74 := fun u => h.c1448 a0 u b8
  exact h.c1439 b4 b5 b10 b9 a1

private theorem c1873 : v 69 → ¬v 52 → v 205 → ¬v 206 → v 209 → v 210 → False := by
  intro a0 a1 a2 a3 a4 a5
  have b0 : ¬v 51 := fun u => c1754 h a0 u
  have b1 : ¬v 81 := fun u => c1868 h u a0
  have b2 : ¬v 29 := fun u => c1870 h u a0 a2 a3 a4 a5
  have b3 : v 70 := Classical.byContradiction fun u => c1783 h b2 b0 u
  have b4 : v 78 := Classical.byContradiction fun u => c1871 h u b3 a0 a3
  have b5 : ¬v 84 := fun u => c1750 h u b4 a4
  have b6 : v 59 := Classical.byContradiction fun u => c1746 h b5 u b1 a5
  have b7 : v 44 := Classical.byContradiction fun u => c1808 h u b1 b5 a5
  exact c1809 h a1 b2 b7 b6 a0

private theorem c1874 : ¬v 81 → v 73 → ¬v 204 → v 205 → ¬v 206 → v 209 → v 210 → False := by
  intro a0 a1 a2 a3 a4 a5 a6
  have b0 : ¬v 52 := fun u => c1819 h a1 u
  have b1 : ¬v 69 := fun u => c1873 h u b0 a3 a4 a5 a6
  have b2 : v 82 := Classical.byContradiction fun u => h.c1422 b1 a1 u
  have b3 : v 202 := Classical.byContradiction fun u => c1696 h b1 a0 u
  have b4 : ¬v 70 := fun u => h.c1408 b1 u a0
  have b5 : ¬v 72 := fun u => h.c1410 b1 u a0
  have b6 : v 83 := Classical.byContradiction fun u => h.c1502 a0 b2 u
  have b7 : v 51 := Classical.byContradiction fun u => c1827 h u b1 b3 a3 a4 a5 a6
  have b8 : v 74 := Classical.byContradiction fun u => h.c1442 b5 a1 u
  have b9 : ¬v 71 := fun u => c1836 h u b7
  exact h.c1438 b4 b9 b8 b6 a2

private theorem c1878 : v 41 → v 141 → v 177 → v 56 → v 66 → v 143 → ¬v 37 → ¬v 32 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  have b0 : ¬v 30 := fun u => h.c747 u a7 a3
  have b1 : ¬v 35 := fun u => h.c867 u a6 a4
  have b2 : v 157 := Classical.byContradiction fun u => h.c874 b1 a6 a0 a4 u
  have b3 : v 147 := Classical.byContradiction fun u => h.c754 b0 a7 a0 a3 u
  exact h.c1584 a1 a5 b3 b2 a2

private theorem c1879 : ¬v 42 → v 175 → ¬v 47 → v 170 → ¬v 43 → ¬v 49 → ¬v 41 → ¬v 80 → ¬v 78 → v 209 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  have b0 : v 171 := Classical.byContradiction fun u => h.c1041 a0 a4 a5 a7 u
  have b1 : v 169 := Classical.byContradiction fun u => h.c1017 a6 a0 a2 a8 u
  exact h.c1616 b1 a3 b0 a1 a9

private theorem c1881 : ¬v 49 → v 170 → ¬v 48 → ¬v 43 → v 169 → ¬v 47 → ¬v 42 → ¬v 80 → ¬v 84 → v 209 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  have b0 : v 171 := Classical.byContradiction fun u => h.c1041 a6 a3 a0 a7 u
  have b1 : v 175 := Classical.byContradiction fun u => h.c1089 a5 a2 a0 a8 u
  exact h.c1616 a4 a1 b0 b1 a9

private theorem c1882 : v 170 → ¬v 48 → v 209 → ¬v 43 → v 169 → ¬v 47 → ¬v 42 → ¬v 80 → ¬v 84 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  have b0 : v 49 := Classical.byContradiction fun u => c1881 h u a0 a1 a3 a4 a5 a6 a7 a8 a2
  exact h.c1038 a6 b0 a7

private theorem c1883 : ¬v 204 → v 205 → v 210 → v 209 → v 208 → ¬v 206 → False := by
  intro a0 a1 a2 a3 a4 a5
  have b0 : v 73 := Classical.byContradiction fun u => c1872 h u a0 a2 a3 a1 a5 a4
  have b1 : ¬v 52 := fun u => c1819 h b0 u
  have b2 : ¬v 69 := fun u => c1873 h u b1 a1 a5 a3 a2
  have b3 : v 81 := Classical.byContradiction fun u => c1874 h u b0 a0 a1 a5 a3 a2
  have b4 : ¬v 84 := fun u => c1735 h u b3 a2
  have b5 : v 72 := Classical.byContradiction fun u => c1780 h b1 b4 u a1
  have b6 : v 202 := Classical.byContradiction fun u => c1801 h b5 b4 b2 u a5 a3
  have b7 : v 51 := Classical.byContradiction fun u => c1827 h u b2 b6 a1 a5 a3 a2
  have b8 : ¬v 70 := fun u => c1727 h b7 u
  have b9 : ¬v 71 := fun u => c1836 h u b7
  have b10 : ¬v 29 := fun u => c1837 h u b7
  have b11 : ¬v 74 := fun u => c1862 h u b8 b9 a0
  have b12 : ¬v 32 := fun u => h.c700 b10 u b1
  have b13 : ¬v 37 := fun u => h.c702 b10 u b1
  have b14 : v 83 := Classical.byContradiction fun u => h.c1437 b8 b9 b11 u a0
  have b15 : v 53 := Classical.byContradiction fun u => c1861 h b11 u b10
  have b16 : v 143 := Classical.byContradiction fun u => h.c705 b10 b12 b13 b1 u
  have b17 : ¬v 76 := fun u => c1829 h b14 u a4
  have b18 : v 62 := Classical.byContradiction fun u => h.c1178 b1 b15 u
  have b19 : ¬v 75 := fun u => h.c1455 u b17 b3
  have b20 : ¬v 78 := fun u => h.c1462 b19 b17 u b3 a5
  have b21 : v 66 := Classical.byContradiction fun u => h.c1374 u b5 b20
  have b22 : ¬v 79 := fun u => h.c1492 b20 u b4
  have b23 : ¬v 80 := fun u => h.c1494 b20 u b4
  have b24 : v 56 := Classical.byContradiction fun u => h.c1254 u b18 b20
  have b25 : ¬v 50 := fun u => c1713 h u b21
  have b26 : ¬v 35 := fun u => h.c867 u b13 b21
  have b27 : v 177 := Classical.byContradiction fun u => h.c1114 b25 b1 b24 b21 u
  have b28 : ¬v 30 := fun u => h.c747 u b12 b24
  have b29 : v 141 := Classical.byContradiction fun u => h.c681 b10 b28 b26 b25 u
  have b30 : ¬v 41 := fun u => c1878 h u b29 b27 b24 b21 b16 b13 b12
  have b31 : ¬v 42 := fun u => h.c1012 b30 u b20
  have b32 : ¬v 47 := fun u => h.c1014 b30 u b20
  have b33 : v 169 := Classical.byContradiction fun u => h.c1017 b30 b31 b32 b20 u
  have b34 : ¬v 43 := fun u => h.c1024 b30 u b22
  have b35 : ¬v 48 := fun u => h.c1026 b30 u b22
  have b36 : v 170 := Classical.byContradiction fun u => h.c1029 b30 b34 b35 b22 u
  exact c1882 h b36 b35 a3 b34 b33 b32 b31 b23 b4

private theorem c1884 : v 205 → v 207 → v 208 → v 209 → v 210 → False := by
  intro a0 a1 a2 a3 a4
  have b0 : ¬v 206 := fun u => h.c1638 u a1 a2 a3 a4
  have b1 : ¬v 204 := fun u => c1840 h u a0 a1 a2 a3 a4
  exact c1883 h b1 a0 a4 a3 a2 b0

private theorem c1885 : v 29 → v 56 → v 66 → ¬v 75 → ¬v 59 → ¬v 69 → False := by
  intro a0 a1 a2 a3 a4 a5
  have b0 : v 65 := Classical.byContradiction fun u => h.c1334 u a2 a5
  have b1 : v 196 := Classical.byContradiction fun u => h.c1343 b0 a2 a5 a3 u
  have b2 : ¬v 50 := fun u => c1713 h u a2
  have b3 : ¬v 52 := fun u => c1778 h a0 u
  have b4 : ¬v 51 := fun u => c1837 h a0 u
  have b5 : v 180 := Classical.byContradiction fun u => h.c1149 b4 b3 a4 a5 u
  exact c1825 h a1 b1 a2 a3 b0 b2 b5 a4 b3 b4

private theorem c1886 : v 52 → ¬v 84 → ¬v 205 → False := by
  intro a0 a1 a2
  have b0 : ¬v 72 := fun u => c1810 h a0 u
  have b1 : ¬v 73 := fun u => c1819 h u a0
  have b2 : ¬v 74 := fun u => h.c1446 b0 u a1
  exact h.c1449 b0 b1 b2 a1 a2

private theorem c1887 : ¬v 32 → ¬v 29 → v 56 → ¬v 37 → v 66 → v 41 → ¬v 52 → False := by
  intro a0 a1 a2 a3 a4 a5 a6
  have b0 : ¬v 50 := fun u => c1713 h u a4
  have b1 : v 177 := Classical.byContradiction fun u => h.c1114 b0 a6 a2 a4 u
  have b2 : ¬v 35 := fun u => h.c865 u a3 a5
  have b3 : ¬v 30 := fun u => h.c745 u a0 a5
  have b4 : v 141 := Classical.byContradiction fun u => h.c681 a1 b3 b2 b0 u
  have b5 : v 143 := Classical.byContradiction fun u => h.c705 a1 a0 a3 a6 u
  exact c1878 h a5 b4 b1 a2 a4 b5 a3 a0

private theorem c1888 : ¬v 29 → v 56 → ¬v 52 → ¬v 37 → v 66 → v 41 → False := by
  intro a0 a1 a2 a3 a4 a5
  have b0 : v 32 := Classical.byContradiction fun u => c1887 h u a0 a1 a3 a4 a5 a2
  exact h.c700 a0 b0 a2

private theorem c1889 : v 56 → ¬v 37 → v 66 → ¬v 75 → ¬v 59 → ¬v 69 → v 41 → ¬v 52 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  have b0 : ¬v 29 := fun u => c1885 h u a0 a2 a3 a4 a5
  exact c1888 h b0 a0 a7 a1 a2 a6

private theorem c1890 : ¬v 56 → ¬v 78 → ¬v 84 → ¬v 80 → v 209 → False := by
  intro a0 a1 a2 a3 a4
  have b0 : ¬v 79 := fun u => h.c1492 a1 u a2
  have b1 : ¬v 57 := fun u => h.c1252 a0 u a1
  have b2 : v 64 := Classical.byContradiction fun u => c1731 h u a2 b0 a0 b1 a1 a4
  exact h.c1278 b1 b2 a3

private theorem c1891 : v 66 → ¬v 75 → ¬v 59 → ¬v 69 → v 56 → v 41 → ¬v 52 → False := by
  intro a0 a1 a2 a3 a4 a5 a6
  have b0 : ¬v 29 := fun u => c1885 h u a4 a0 a1 a2 a3
  have b1 : v 37 := Classical.byContradiction fun u => c1889 h a4 u a0 a1 a2 a3 a5 a6
  exact h.c702 b0 b1 a6

private theorem c1893 : ¬v 72 → ¬v 84 → ¬v 205 → False := by
  intro a0 a1 a2
  have b0 : ¬v 73 := fun u => h.c1444 a0 u a1
  have b1 : ¬v 74 := fun u => h.c1446 a0 u a1
  exact h.c1449 a0 b0 b1 a1 a2

private theorem c1894 : v 81 → ¬v 51 → ¬v 50 → v 72 → ¬v 84 → ¬v 206 → v 209 → False := by
  intro a0 a1 a2 a3 a4 a5 a6
  have b0 : ¬v 69 := fun u => c1868 h a0 u
  have b1 : ¬v 70 := fun u => c1799 h a2 u b0 a0 a4 a3 a5 a6
  exact c1826 h b1 a3 a4 a0 a1 b0 a5 a6

private theorem c1896 : v 69 → ¬v 66 → ¬v 52 → ¬v 84 → v 210 → False := by
  intro a0 a1 a2 a3 a4
  have b0 : ¬v 81 := fun u => c1868 h u a0
  have b1 : ¬v 65 := fun u => h.c1333 u a1 a0
  have b2 : v 59 := Classical.byContradiction fun u => c1746 h a3 u b0 a4
  have b3 : v 44 := Classical.byContradiction fun u => c1808 h u b0 a3 a4
  have b4 : v 50 := Classical.byContradiction fun u => c1793 h a1 a2 b1 u b2 a0
  have b5 : v 29 := Classical.byContradiction fun u => c1809 h a2 u b3 b2 a0
  exact c1788 h b5 b4

private theorem c1897 : v 29 → v 81 → v 72 → ¬v 84 → ¬v 206 → v 209 → False := by
  intro a0 a1 a2 a3 a4 a5
  have b0 : ¬v 50 := fun u => c1788 h a0 u
  have b1 : ¬v 51 := fun u => c1837 h a0 u
  exact c1894 h a1 b1 b0 a2 a3 a4 a5

private theorem c1898 : v 78 → ¬v 84 → ¬v 80 → v 207 → v 208 → v 209 → v 210 → False := by
  intro a0 a1 a2 a3 a4 a5 a6
  have b0 : v 16 := Classical.byContradiction fun u => h.c1654 u
  have b1 : v 17 := Classical.byContradiction fun u => h.c1655 u
  have b2 : v 26 := Classical.byContradiction fun u => h.c1664 u
  have b3 : ¬v 205 := fun u => c1884 h u a3 a4 a5 a6
  have b4 : v 72 := Classical.byContradiction fun u => c1893 h u a1 b3
  have b5 : v 128 := Classical.byContradiction fun u => h.c528 b0 b1 b2 b4 u
  have b6 : ¬v 52 := fun u => c1886 h u a1 b3
  have b7 : ¬v 206 := fun u => h.c1638 u a3 a4 a5 a6
  have b8 : ¬v 66 := fun u => c1794 h u a0 b5
  have b9 : ¬v 69 := fun u => c1896 h u b8 b6 a1 a6
  have b10 : v 81 := Classical.byContradiction fun u => h.c1410 b9 b4 u
  have b11 : ¬v 75 := fun u => c1694 h u a0 b10 b7
  have b12 : v 76 := Classical.byContradiction fun u => h.c1462 b11 u a0 b10 b7
  have b13 : ¬v 83 := fun u => c1829 h u b12 a4
  have b14 : ¬v 29 := fun u => c1897 h u b10 b4 a1 b7 a5
  have b15 : v 73 := Classical.byContradiction fun u => c1835 h u b14 b6
  have b16 : v 74 := Classical.byContradiction fun u => h.c1451 b4 b15 u a1 b3
  have b17 : v 70 := Classical.byContradiction fun u => h.c1434 u b16 b13
  have b18 : v 67 := Classical.byContradiction fun u => h.c1398 u b16 a2
  have b19 : v 50 := Classical.byContradiction fun u => c1799 h u b17 b9 b10 a1 b4 b7 a5
  exact c1748 h b19 b18

private theorem c1900 : v 69 → v 75 → ¬v 78 → ¬v 206 → False := by
  intro a0 a1 a2 a3
  have b0 : ¬v 76 := fun u => c1718 h a2 u a1 a3
  have b1 : ¬v 51 := fun u => c1754 h a0 u
  have b2 : ¬v 70 := fun u => c1871 h a2 u a0 a3
  have b3 : ¬v 65 := fun u => c1821 h u a1 a2 a0 a3
  have b4 : v 29 := Classical.byContradiction fun u => c1783 h u b1 b2
  have b5 : ¬v 67 := fun u => h.c1346 b3 u b2
  have b6 : v 197 := Classical.byContradiction fun u => h.c1353 b3 b5 b2 b0 u
  have b7 : ¬v 50 := fun u => c1788 h b4 u
  exact c1717 h b0 b6 b3 b7

private theorem c1902 : v 52 → ¬v 76 → v 75 → ¬v 205 → ¬v 69 → ¬v 81 → v 84 → False := by
  intro a0 a1 a2 a3 a4 a5 a6
  have b0 : v 202 := Classical.byContradiction fun u => c1696 h a4 a5 u
  have b1 : v 51 := Classical.byContradiction fun u => c1823 h a5 u a4 b0
  have b2 : ¬v 29 := fun u => c1837 h u b1
  have b3 : ¬v 72 := fun u => h.c1410 a4 u a5
  have b4 : ¬v 62 := fun u => c1855 h u a6
  have b5 : ¬v 73 := fun u => c1819 h u a0
  have b6 : ¬v 53 := fun u => c1860 h u b4 a2 a5 a1 a0 b1 a4
  have b7 : ¬v 74 := fun u => h.c1450 b3 b5 u a6 a3
  exact c1861 h b7 b6 b2

private theorem c1903 : ¬v 52 → ¬v 29 → ¬v 72 → ¬v 62 → False := by
  intro a0 a1 a2 a3
  have b0 : ¬v 53 := fun u => h.c1178 a0 u a3
  have b1 : v 183 := Classical.byContradiction fun u => h.c1185 a0 b0 a3 a2 u
  have b2 : ¬v 32 := fun u => h.c700 a1 u a0
  have b3 : ¬v 37 := fun u => h.c702 a1 u a0
  have b4 : v 143 := Classical.byContradiction fun u => h.c705 a1 b2 b3 a0 u
  have b5 : ¬v 33 := fun u => h.c712 a1 u b0
  have b6 : ¬v 38 := fun u => h.c714 a1 u b0
  have b7 : v 144 := Classical.byContradiction fun u => h.c717 a1 b5 b6 b0 u
  have b8 : ¬v 47 := fun u => h.c822 b2 u a3
  have b9 : v 163 := Classical.byContradiction fun u => h.c945 b3 b6 b8 a2 u
  have b10 : v 153 := Classical.byContradiction fun u => h.c825 b2 b5 b8 a3 u
  exact h.c1590 b4 b7 b10 b9 b1

private theorem c1904 : ¬v 76 → v 75 → v 208 → v 209 → ¬v 69 → v 210 → v 84 → False := by
  intro a0 a1 a2 a3 a4 a5 a6
  have b0 : ¬v 62 := fun u => c1855 h u a6
  have b1 : ¬v 81 := fun u => c1735 h a6 u a5
  have b2 : ¬v 72 := fun u => h.c1410 a4 u b1
  have b3 : v 202 := Classical.byContradiction fun u => c1696 h a4 b1 u
  have b4 : v 51 := Classical.byContradiction fun u => c1823 h b1 u a4 b3
  have b5 : ¬v 29 := fun u => c1837 h u b4
  have b6 : v 52 := Classical.byContradiction fun u => c1903 h u b5 b2 b0
  have b7 : ¬v 73 := fun u => c1819 h u b6
  have b8 : ¬v 66 := fun u => h.c1339 u a4 a1
  have b9 : ¬v 68 := fun u => h.c1382 b8 u b7
  have b10 : ¬v 67 := fun u => h.c1370 b8 u b2
  have b11 : ¬v 78 := fun u => c1750 h a6 u a3
  have b12 : v 199 := Classical.byContradiction fun u => h.c1377 b8 b10 b2 b11 u
  have b13 : ¬v 65 := fun u => h.c1337 u a4 a1
  have b14 : ¬v 71 := fun u => c1836 h u b4
  have b15 : ¬v 70 := fun u => h.c1408 a4 u b1
  have b16 : v 205 := Classical.byContradiction fun u => c1902 h b6 a0 a1 u a4 b1 a6
  have b17 : ¬v 53 := fun u => c1860 h u b0 a1 b1 a0 b6 b4 a4
  have b18 : v 197 := Classical.byContradiction fun u => h.c1353 b13 b10 b15 a0 u
  have b19 : ¬v 207 := fun u => c1884 h b16 u a2 a3 a5
  have b20 : v 74 := Classical.byContradiction fun u => c1861 h u b17 b5
  have b21 : v 80 := Classical.byContradiction fun u => h.c1398 b10 b20 u
  have b22 : v 201 := Classical.byContradiction fun u => h.c1402 b10 b9 b20 b21 u
  have b23 : v 204 := Classical.byContradiction fun u => c1862 h b20 b15 b14 u
  have b24 : ¬v 198 := fun u => h.c1635 b18 u b22 b23 a2
  have b25 : ¬v 200 := fun u => h.c1636 b12 u b22 b16 a3
  have b26 : ¬v 203 := fun u => h.c1637 b3 u b23 b16 a5
  have b27 : v 77 := Classical.byContradiction fun u => c1702 h u b13 b24
  have b28 : v 79 := Classical.byContradiction fun u => c1757 h b8 u b7 b25
  have b29 : v 82 := Classical.byContradiction fun u => h.c1425 a4 b14 b7 u b26
  exact h.c1476 a1 b27 b28 b29 b19

private theorem c1905 : ¬v 30 → v 156 → v 176 → v 142 → v 35 → ¬v 31 → ¬v 55 → v 50 → ¬v 29 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  have b0 : ¬v 40 := fun u => h.c740 a5 u a6
  have b1 : v 146 := Classical.byContradiction fun u => h.c741 a0 a5 b0 a6 u
  have b2 : v 141 := Classical.byContradiction fun u => h.c682 a8 a0 a4 a7 u
  exact h.c1583 b2 a3 b1 a1 a2

private theorem c1906 : v 75 → v 208 → v 209 → ¬v 69 → v 210 → v 84 → False := by
  intro a0 a1 a2 a3 a4 a5
  have b0 : v 9 := Classical.byContradiction fun u => h.c1647 u
  have b1 : v 11 := Classical.byContradiction fun u => h.c1649 u
  have b2 : v 1 := Classical.byContradiction fun u => h.c1639 u
  have b3 : v 20 := Classical.byContradiction fun u => h.c1658 u
  have b4 : v 5 := Classical.byContradiction fun u => h.c1643 u
  have b5 : v 3 := Classical.byContradiction fun u => h.c1641 u
  have b6 : ¬v 78 := fun u => c1750 h a5 u a2
  have b7 : ¬v 62 := fun u => c1855 h u a5
  have b8 : ¬v 81 := fun u => c1735 h a5 u a4
  have b9 : ¬v 72 := fun u => h.c1410 a3 u b8
  have b10 : v 202 := Classical.byContradiction fun u => c1696 h a3 b8 u
  have b11 : v 51 := Classical.byContradiction fun u => c1823 h b8 u a3 b10
  have b12 : ¬v 29 := fun u => c1837 h u b11
  have b13 : v 52 := Classical.byContradiction fun u => c1903 h u b12 b9 b7
  have b14 : ¬v 71 := fun u => c1836 h u b11
  have b15 : ¬v 70 := fun u => h.c1408 a3 u b8
  have b16 : ¬v 66 := fun u => h.c1339 u a3 a0
  have b17 : ¬v 65 := fun u => h.c1337 u a3 a0
  have b18 : v 50 := Classical.byContradiction fun u => h.c1108 u b13 b16
  have b19 : v 76 := Classical.byContradiction fun u => c1904 h u a0 a1 a2 a3 a4 a5
  have b20 : ¬v 83 := fun u => c1829 h u b19 a1
  have b21 : ¬v 74 := fun u => h.c1434 b15 u b20
  have b22 : v 53 := Classical.byContradiction fun u => c1861 h b21 u b12
  have b23 : v 204 := Classical.byContradiction fun u => h.c1437 b15 b14 b21 b20 u
  have b24 : v 56 := Classical.byContradiction fun u => c1853 h u b7 b22 b16 b6 b13
  have b25 : v 59 := Classical.byContradiction fun u => c1848 h u b22 b8 b13 b11 a3
  have b26 : v 36 := Classical.byContradiction fun u => c1830 h u b20 b15 b23
  have b27 : v 112 := Classical.byContradiction fun u => h.c336 b0 b1 b3 b24 u
  have b28 : ¬v 55 := fun u => c1857 h u b24 b25 a0
  have b29 : ¬v 31 := fun u => c1847 h b25 u
  have b30 : v 35 := Classical.byContradiction fun u => h.c856 u b26 b17
  have b31 : v 142 := Classical.byContradiction fun u => h.c694 b12 b29 b26 b11 u
  have b32 : v 176 := Classical.byContradiction fun u => h.c1103 b18 b11 b28 b17 u
  have b33 : ¬v 40 := fun u => h.c740 b29 u b28
  have b34 : v 156 := Classical.byContradiction fun u => h.c863 b30 b26 b33 b17 u
  have b35 : v 30 := Classical.byContradiction fun u => c1905 h u b34 b32 b31 b30 b29 b28 b18 b12
  have b36 : v 86 := Classical.byContradiction fun u => h.c24 b2 b5 b0 b35 u
  have b37 : v 32 := Classical.byContradiction fun u => h.c747 b35 u b24
  have b38 : v 41 := Classical.byContradiction fun u => h.c749 b35 u b24
  have b39 : v 147 := Classical.byContradiction fun u => h.c756 b35 b37 b38 b24 u
  have b40 : v 88 := Classical.byContradiction fun u => h.c48 b2 b4 b1 b37 u
  have b41 : v 97 := Classical.byContradiction fun u => h.c156 b5 b4 b3 b38 u
  exact h.c1519 b36 b40 b41 b27 b39

private theorem c1907 : ¬v 65 → v 206 → ¬v 75 → ¬v 78 → ¬v 70 → v 202 → ¬v 72 → ¬v 69 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  have b0 : ¬v 76 := fun u => h.c1454 a2 u a3
  have b1 : ¬v 66 := fun u => h.c1334 a0 u a7
  have b2 : ¬v 67 := fun u => h.c1346 a0 u a4
  have b3 : v 196 := Classical.byContradiction fun u => h.c1341 a0 b1 a7 a2 u
  have b4 : v 197 := Classical.byContradiction fun u => h.c1353 a0 b2 a4 b0 u
  have b5 : v 199 := Classical.byContradiction fun u => h.c1377 b1 b2 a6 a3 u
  exact h.c1633 b3 b4 b5 a5 a1

private theorem c1908 : v 50 → v 65 → v 51 → False := by
  intro a0 a1 a2
  have b0 : v 15 := Classical.byContradiction fun u => h.c1653 u
  have b1 : v 10 := Classical.byContradiction fun u => h.c1648 u
  have b2 : v 19 := Classical.byContradiction fun u => h.c1657 u
  have b3 : v 14 := Classical.byContradiction fun u => h.c1652 u
  have b4 : v 9 := Classical.byContradiction fun u => h.c1647 u
  have b5 : v 8 := Classical.byContradiction fun u => h.c1646 u
  have b6 : v 55 := Classical.byContradiction fun u => h.c1099 a2 u a1
  have b7 : v 111 := Classical.byContradiction fun u => h.c324 b4 b1 b2 b6 u
  have b8 : v 121 := Classical.byContradiction fun u => h.c444 b3 b0 b2 a1 u
  have b9 : v 107 := Classical.byContradiction fun u => h.c276 b5 b1 b0 a2 u
  have b10 : v 106 := Classical.byContradiction fun u => h.c264 b5 b4 b3 a0 u
  have b11 : v 176 := Classical.byContradiction fun u => h.c1104 a0 a2 b6 a1 u
  exact h.c1548 b10 b9 b7 b8 b11

private theorem c1909 : ¬v 67 → ¬v 50 → ¬v 29 → False := by
  intro a0 a1 a2
  have b0 : ¬v 30 := fun u => h.c676 a2 u a1
  have b1 : ¬v 35 := fun u => h.c678 a2 u a1
  have b2 : v 141 := Classical.byContradiction fun u => h.c681 a2 b0 b1 a1 u
  have b3 : ¬v 53 := fun u => h.c1120 a1 u a0
  have b4 : ¬v 57 := fun u => h.c1122 a1 u a0
  have b5 : v 178 := Classical.byContradiction fun u => h.c1125 a1 b3 b4 a0 u
  have b6 : ¬v 38 := fun u => h.c880 b1 u a0
  have b7 : ¬v 42 := fun u => h.c882 b1 u a0
  have b8 : ¬v 33 := fun u => h.c712 a2 u b3
  have b9 : v 144 := Classical.byContradiction fun u => h.c717 a2 b8 b6 b3 u
  have b10 : v 148 := Classical.byContradiction fun u => h.c765 b0 b8 b7 b4 u
  have b11 : ¬v 158 := fun u => h.c1585 b2 b9 b10 u b5
  exact h.c885 b1 b6 b7 a0 b11

private theorem c1910 : ¬v 75 → ¬v 78 → v 52 → ¬v 69 → ¬v 81 → False := by
  intro a0 a1 a2 a3 a4
  have b0 : v 202 := Classical.byContradiction fun u => c1696 h a3 a4 u
  have b1 : v 51 := Classical.byContradiction fun u => c1823 h a4 u a3 b0
  have b2 : ¬v 29 := fun u => c1837 h u b1
  have b3 : ¬v 70 := fun u => h.c1408 a3 u a4
  have b4 : ¬v 72 := fun u => h.c1410 a3 u a4
  have b5 : v 206 := Classical.byContradiction fun u => c1715 h a0 a1 a4 u
  have b6 : ¬v 76 := fun u => h.c1454 a0 u a1
  have b7 : v 65 := Classical.byContradiction fun u => c1907 h u b5 a0 a1 b3 b0 b4 a3
  have b8 : ¬v 50 := fun u => c1908 h u b7 b1
  have b9 : v 66 := Classical.byContradiction fun u => h.c1108 b8 a2 u
  have b10 : v 196 := Classical.byContradiction fun u => h.c1343 b7 b9 a3 a0 u
  have b11 : v 67 := Classical.byContradiction fun u => c1909 h u b8 b2
  have b12 : v 199 := Classical.byContradiction fun u => h.c1379 b9 b11 b4 a1 u
  have b13 : v 197 := Classical.byContradiction fun u => h.c1355 b7 b11 b3 b6 u
  exact h.c1633 b10 b13 b12 b0 b5

private theorem c1911 : ¬v 76 → v 209 → ¬v 69 → v 210 → v 84 → False := by
  intro a0 a1 a2 a3 a4
  have b0 : v 19 := Classical.byContradiction fun u => h.c1657 u
  have b1 : v 22 := Classical.byContradiction fun u => h.c1660 u
  have b2 : v 20 := Classical.byContradiction fun u => h.c1658 u
  have b3 : v 27 := Classical.byContradiction fun u => h.c1665 u
  have b4 : v 25 := Classical.byContradiction fun u => h.c1663 u
  have b5 : v 23 := Classical.byContradiction fun u => h.c1661 u
  have b6 : ¬v 62 := fun u => c1855 h u a4
  have b7 : ¬v 81 := fun u => c1735 h a4 u a3
  have b8 : ¬v 72 := fun u => h.c1410 a2 u b7
  have b9 : v 202 := Classical.byContradiction fun u => c1696 h a2 b7 u
  have b10 : v 51 := Classical.byContradiction fun u => c1823 h b7 u a2 b9
  have b11 : ¬v 29 := fun u => c1837 h u b10
  have b12 : v 52 := Classical.byContradiction fun u => c1903 h u b11 b8 b6
  have b13 : ¬v 73 := fun u => c1819 h u b12
  have b14 : ¬v 78 := fun u => c1750 h a4 u a1
  have b15 : v 75 := Classical.byContradiction fun u => c1910 h u b14 b12 a2 b7
  have b16 : ¬v 66 := fun u => h.c1339 u a2 b15
  have b17 : ¬v 68 := fun u => h.c1382 b16 u b13
  have b18 : ¬v 67 := fun u => h.c1370 b16 u b8
  have b19 : v 199 := Classical.byContradiction fun u => h.c1377 b16 b18 b8 b14 u
  have b20 : ¬v 208 := fun u => c1906 h b15 u a1 a2 a3 a4
  have b21 : v 131 := Classical.byContradiction fun u => h.c564 b0 b2 b5 b15 u
  have b22 : ¬v 71 := fun u => c1836 h u b10
  have b23 : ¬v 70 := fun u => h.c1408 a2 u b7
  have b24 : v 205 := Classical.byContradiction fun u => c1902 h b12 a0 b15 u a2 b7 a4
  have b25 : ¬v 53 := fun u => c1860 h u b6 b15 b7 a0 b12 b10 a2
  have b26 : v 74 := Classical.byContradiction fun u => c1861 h u b25 b11
  have b27 : v 83 := Classical.byContradiction fun u => h.c1434 b23 b26 u
  have b28 : v 80 := Classical.byContradiction fun u => h.c1398 b18 b26 u
  have b29 : v 201 := Classical.byContradiction fun u => h.c1402 b18 b17 b26 b28 u
  have b30 : v 204 := Classical.byContradiction fun u => c1862 h b26 b23 b22 u
  have b31 : v 77 := Classical.byContradiction fun u => h.c1486 a0 u b28 b27 b20
  have b32 : ¬v 200 := fun u => h.c1636 b19 u b29 b24 a1
  have b33 : ¬v 203 := fun u => h.c1637 b9 u b30 b24 a3
  have b34 : v 133 := Classical.byContradiction fun u => h.c588 b0 b1 b4 b31 u
  have b35 : v 79 := Classical.byContradiction fun u => c1757 h b16 u b13 b32
  have b36 : v 82 := Classical.byContradiction fun u => h.c1425 a2 b22 b13 u b33
  have b37 : v 135 := Classical.byContradiction fun u => h.c612 b2 b1 b3 b35 u
  have b38 : v 138 := Classical.byContradiction fun u => h.c648 b5 b4 b3 b36 u
  have b39 : v 207 := Classical.byContradiction fun u => h.c1476 b15 b31 b35 b36 u
  exact h.c1579 b21 b34 b37 b38 b39

private theorem c1912 : v 74 → v 76 → ¬v 67 → ¬v 208 → ¬v 70 → False := by
  intro a0 a1 a2 a3 a4
  have b0 : v 83 := Classical.byContradiction fun u => h.c1434 a4 a0 u
  have b1 : v 80 := Classical.byContradiction fun u => h.c1398 a2 a0 u
  have b2 : v 77 := Classical.byContradiction fun u => h.c1479 a1 u b0
  exact h.c1488 a1 b2 b1 b0 a3

private theorem c1913 : v 83 → v 76 → ¬v 208 → False := by
  intro a0 a1 a2
  have b0 : v 80 := Classical.byContradiction fun u => h.c1481 a1 u a0
  have b1 : v 77 := Classical.byContradiction fun u => h.c1479 a1 u a0
  exact h.c1488 a1 b1 b0 a0 a2

private theorem c1914 : v 209 → ¬v 69 → v 210 → v 84 → False := by
  intro a0 a1 a2 a3
  have b0 : v 9 := Classical.byContradiction fun u => h.c1647 u
  have b1 : v 11 := Classical.byContradiction fun u => h.c1649 u
  have b2 : v 1 := Classical.byContradiction fun u => h.c1639 u
  have b3 : v 20 := Classical.byContradiction fun u => h.c1658 u
  have b4 : v 5 := Classical.byContradiction fun u => h.c1643 u
  have b5 : v 3 := Classical.byContradiction fun u => h.c1641 u
  have b6 : ¬v 62 := fun u => c1855 h u a3
  have b7 : ¬v 81 := fun u => c1735 h a3 u a2
  have b8 : ¬v 72 := fun u => h.c1410 a1 u b7
  have b9 : v 202 := Classical.byContradiction fun u => c1696 h a1 b7 u
  have b10 : v 51 := Classical.byContradiction fun u => c1823 h b7 u a1 b9
  have b11 : ¬v 29 := fun u => c1837 h u b10
  have b12 : v 52 := Classical.byContradiction fun u => c1903 h u b11 b8 b6
  have b13 : ¬v 71 := fun u => c1836 h u b10
  have b14 : ¬v 70 := fun u => h.c1408 a1 u b7
  have b15 : ¬v 78 := fun u => c1750 h a3 u a0
  have b16 : v 75 := Classical.byContradiction fun u => c1910 h u b15 b12 a1 b7
  have b17 : ¬v 66 := fun u => h.c1339 u a1 b16
  have b18 : ¬v 65 := fun u => h.c1337 u a1 b16
  have b19 : ¬v 208 := fun u => c1906 h b16 u a0 a1 a2 a3
  have b20 : ¬v 67 := fun u => h.c1370 b17 u b8
  have b21 : v 50 := Classical.byContradiction fun u => h.c1108 u b12 b17
  have b22 : v 76 := Classical.byContradiction fun u => c1911 h u a0 a1 a2 a3
  have b23 : ¬v 74 := fun u => c1912 h u b22 b20 b19 b14
  have b24 : v 53 := Classical.byContradiction fun u => c1861 h b23 u b11
  have b25 : v 56 := Classical.byContradiction fun u => c1853 h u b6 b24 b17 b15 b12
  have b26 : v 59 := Classical.byContradiction fun u => c1848 h u b24 b7 b12 b10 a1
  have b27 : v 112 := Classical.byContradiction fun u => h.c336 b0 b1 b3 b25 u
  have b28 : ¬v 55 := fun u => c1857 h u b25 b26 b16
  have b29 : ¬v 31 := fun u => c1847 h b26 u
  have b30 : v 176 := Classical.byContradiction fun u => h.c1103 b21 b10 b28 b18 u
  have b31 : ¬v 40 := fun u => h.c740 b29 u b28
  have b32 : ¬v 83 := fun u => c1913 h u b22 b19
  have b33 : v 204 := Classical.byContradiction fun u => h.c1437 b14 b13 b23 b32 u
  have b34 : v 36 := Classical.byContradiction fun u => c1830 h u b32 b14 b33
  have b35 : v 35 := Classical.byContradiction fun u => h.c856 u b34 b18
  have b36 : v 142 := Classical.byContradiction fun u => h.c694 b11 b29 b34 b10 u
  have b37 : v 156 := Classical.byContradiction fun u => h.c863 b35 b34 b31 b18 u
  have b38 : v 30 := Classical.byContradiction fun u => c1905 h u b37 b30 b36 b35 b29 b28 b21 b11
  have b39 : v 86 := Classical.byContradiction fun u => h.c24 b2 b5 b0 b38 u
  have b40 : v 32 := Classical.byContradiction fun u => h.c747 b38 u b25
  have b41 : v 41 := Classical.byContradiction fun u => h.c749 b38 u b25
  have b42 : v 147 := Classical.byContradiction fun u => h.c756 b38 b40 b41 b25 u
  have b43 : v 88 := Classical.byContradiction fun u => h.c48 b2 b4 b1 b40 u
  have b44 : v 97 := Classical.byContradiction fun u => h.c156 b5 b4 b3 b41 u
  exact h.c1519 b39 b43 b44 b27 b42

private theorem c1915 : v 56 → v 36 → v 59 → v 50 → ¬v 65 → v 75 → v 51 → False := by
  intro a0 a1 a2 a3 a4 a5 a6
  have b0 : v 9 := Classical.byContradiction fun u => h.c1647 u
  have b1 : v 11 := Classical.byContradiction fun u => h.c1649 u
  have b2 : v 1 := Classical.byContradiction fun u => h.c1639 u
  have b3 : v 20 := Classical.byContradiction fun u => h.c1658 u
  have b4 : v 5 := Classical.byContradiction fun u => h.c1643 u
  have b5 : v 3 := Classical.byContradiction fun u => h.c1641 u
  have b6 : ¬v 31 := fun u => c1847 h a2 u
  have b7 : ¬v 29 := fun u => c1837 h u a6
  have b8 : v 142 := Classical.byContradiction fun u => h.c694 b7 b6 a1 a6 u
  have b9 : v 35 := Classical.byContradiction fun u => h.c856 u a1 a4
  have b10 : v 112 := Classical.byContradiction fun u => h.c336 b0 b1 b3 a0 u
  have b11 : ¬v 55 := fun u => c1857 h u a0 a2 a5
  have b12 : v 176 := Classical.byContradiction fun u => h.c1103 a3 a6 b11 a4 u
  have b13 : ¬v 40 := fun u => h.c740 b6 u b11
  have b14 : v 156 := Classical.byContradiction fun u => h.c863 b9 a1 b13 a4 u
  have b15 : v 30 := Classical.byContradiction fun u => c1905 h u b14 b12 b8 b9 b6 b11 a3 b7
  have b16 : v 86 := Classical.byContradiction fun u => h.c24 b2 b5 b0 b15 u
  have b17 : v 32 := Classical.byContradiction fun u => h.c747 b15 u a0
  have b18 : v 41 := Classical.byContradiction fun u => h.c749 b15 u a0
  have b19 : v 147 := Classical.byContradiction fun u => h.c756 b15 b17 b18 a0 u
  have b20 : v 88 := Classical.byContradiction fun u => h.c48 b2 b4 b1 b17 u
  have b21 : v 97 := Classical.byContradiction fun u => h.c156 b5 b4 b3 b18 u
  exact h.c1519 b16 b20 b21 b10 b19

private theorem c1916 : v 78 → ¬v 209 → v 84 → False := by
  intro a0 a1 a2
  have b0 : v 79 := Classical.byContradiction fun u => h.c1491 a0 u a2
  have b1 : v 80 := Classical.byContradiction fun u => h.c1493 a0 u a2
  exact h.c1500 a0 b0 b1 a2 a1

private theorem c1917 : ¬v 36 → ¬v 69 → ¬v 81 → False := by
  intro a0 a1 a2
  have b0 : ¬v 70 := fun u => h.c1408 a1 u a2
  have b1 : v 202 := Classical.byContradiction fun u => c1696 h a1 a2 u
  have b2 : ¬v 72 := fun u => h.c1410 a1 u a2
  have b3 : ¬v 45 := fun u => h.c918 a0 u b0
  have b4 : ¬v 37 := fun u => h.c904 a0 u a1
  have b5 : ¬v 44 := fun u => h.c906 a0 u a1
  have b6 : ¬v 38 := fun u => h.c916 a0 u b0
  have b7 : v 160 := Classical.byContradiction fun u => h.c909 a0 b4 b5 a1 u
  have b8 : v 161 := Classical.byContradiction fun u => h.c921 a0 b6 b3 b0 u
  have b9 : ¬v 47 := fun u => h.c1052 b3 u a2
  have b10 : v 163 := Classical.byContradiction fun u => h.c945 b4 b6 b9 b2 u
  have b11 : v 172 := Classical.byContradiction fun u => h.c1053 b5 b3 b9 a2 u
  exact h.c1609 b7 b8 b10 b11 b1

private theorem c1918 : v 56 → v 50 → ¬v 65 → v 75 → v 36 → v 51 → False := by
  intro a0 a1 a2 a3 a4 a5
  have b0 : v 59 := Classical.byContradiction fun u => h.c1219 a0 u a3
  exact c1915 h a0 a4 b0 a1 a2 a3 a5

private theorem c1919 : v 75 → ¬v 69 → v 210 → v 84 → False := by
  intro a0 a1 a2 a3
  have b0 : v 20 := Classical.byContradiction fun u => h.c1658 u
  have b1 : v 22 := Classical.byContradiction fun u => h.c1660 u
  have b2 : v 19 := Classical.byContradiction fun u => h.c1657 u
  have b3 : v 27 := Classical.byContradiction fun u => h.c1665 u
  have b4 : v 25 := Classical.byContradiction fun u => h.c1663 u
  have b5 : v 23 := Classical.byContradiction fun u => h.c1661 u
  have b6 : ¬v 81 := fun u => c1735 h a3 u a2
  have b7 : v 36 := Classical.byContradiction fun u => c1917 h u a1 b6
  have b8 : ¬v 209 := fun u => c1914 h u a1 a2 a3
  have b9 : ¬v 78 := fun u => c1916 h u b8 a3
  have b10 : ¬v 62 := fun u => c1855 h u a3
  have b11 : ¬v 72 := fun u => h.c1410 a1 u b6
  have b12 : v 202 := Classical.byContradiction fun u => c1696 h a1 b6 u
  have b13 : v 51 := Classical.byContradiction fun u => c1823 h b6 u a1 b12
  have b14 : ¬v 29 := fun u => c1837 h u b13
  have b15 : v 52 := Classical.byContradiction fun u => c1903 h u b14 b11 b10
  have b16 : ¬v 73 := fun u => c1819 h u b15
  have b17 : ¬v 71 := fun u => c1836 h u b13
  have b18 : ¬v 70 := fun u => h.c1408 a1 u b6
  have b19 : v 131 := Classical.byContradiction fun u => h.c564 b2 b0 b5 a0 u
  have b20 : ¬v 66 := fun u => h.c1339 u a1 a0
  have b21 : ¬v 65 := fun u => h.c1337 u a1 a0
  have b22 : ¬v 67 := fun u => h.c1370 b20 u b11
  have b23 : v 50 := Classical.byContradiction fun u => h.c1108 u b15 b20
  have b24 : ¬v 56 := fun u => c1918 h u b23 b21 a0 b7 b13
  have b25 : ¬v 53 := fun u => c1853 h b24 b10 u b20 b9 b15
  have b26 : v 74 := Classical.byContradiction fun u => c1861 h u b25 b14
  have b27 : v 205 := Classical.byContradiction fun u => h.c1450 b11 b16 b26 a3 u
  have b28 : v 80 := Classical.byContradiction fun u => h.c1398 b22 b26 u
  have b29 : v 204 := Classical.byContradiction fun u => c1862 h b26 b18 b17 u
  have b30 : v 79 := Classical.byContradiction fun u => h.c1498 b9 u b28 a3 b8
  have b31 : ¬v 203 := fun u => h.c1637 b12 u b29 b27 a2
  have b32 : v 135 := Classical.byContradiction fun u => h.c612 b0 b1 b3 b30 u
  have b33 : v 77 := Classical.byContradiction fun u => h.c1465 a0 u b30
  have b34 : v 82 := Classical.byContradiction fun u => h.c1425 a1 b17 b16 u b31
  have b35 : v 133 := Classical.byContradiction fun u => h.c588 b2 b1 b4 b33 u
  have b36 : v 138 := Classical.byContradiction fun u => h.c648 b5 b4 b3 b34 u
  have b37 : v 207 := Classical.byContradiction fun u => h.c1476 a0 b33 b30 b34 u
  exact h.c1579 b19 b35 b32 b36 b37

private theorem c1920 : ¬v 69 → v 210 → v 84 → False := by
  intro a0 a1 a2
  have b0 : ¬v 81 := fun u => c1735 h a2 u a1
  have b1 : ¬v 62 := fun u => c1855 h u a2
  have b2 : ¬v 72 := fun u => h.c1410 a0 u b0
  have b3 : v 202 := Classical.byContradiction fun u => c1696 h a0 b0 u
  have b4 : v 51 := Classical.byContradiction fun u => c1823 h b0 u a0 b3
  have b5 : ¬v 29 := fun u => c1837 h u b4
  have b6 : v 52 := Classical.byContradiction fun u => c1903 h u b5 b2 b1
  have b7 : ¬v 209 := fun u => c1914 h u a0 a1 a2
  have b8 : ¬v 78 := fun u => c1916 h u b7 a2
  have b9 : ¬v 75 := fun u => c1919 h u a0 a1 a2
  exact c1910 h b9 b8 b6 a0 b0

private theorem c1921 : v 40 → v 176 → v 141 → v 142 → v 55 → ¬v 30 → ¬v 35 → ¬v 31 → ¬v 36 → v 65 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  have b0 : v 156 := Classical.byContradiction fun u => h.c862 a6 a8 a0 a9 u
  have b1 : v 146 := Classical.byContradiction fun u => h.c742 a5 a7 a0 a4 u
  exact h.c1583 a2 a3 b1 b0 a1

private theorem c1922 : ¬v 40 → ¬v 75 → ¬v 81 → False := by
  intro a0 a1 a2
  have b0 : ¬v 78 := fun u => h.c1458 a1 u a2
  have b1 : ¬v 76 := fun u => h.c1454 a1 u b0
  have b2 : v 206 := Classical.byContradiction fun u => c1715 h a1 b0 a2 u
  have b3 : ¬v 42 := fun u => h.c988 a0 u b1
  have b4 : ¬v 45 := fun u => h.c990 a0 u b1
  have b5 : v 167 := Classical.byContradiction fun u => h.c993 a0 b3 b4 b1 u
  have b6 : ¬v 41 := fun u => h.c976 a0 u a1
  have b7 : ¬v 44 := fun u => h.c978 a0 u a1
  have b8 : v 166 := Classical.byContradiction fun u => h.c981 a0 b6 b7 a1 u
  have b9 : ¬v 47 := fun u => h.c1016 b3 u b0
  have b10 : v 169 := Classical.byContradiction fun u => h.c1017 b6 b3 b9 b0 u
  have b11 : v 172 := Classical.byContradiction fun u => h.c1053 b7 b4 b9 a2 u
  exact h.c1613 b8 b5 b10 b11 b2

private theorem c1923 : v 60 → v 70 → v 183 → v 180 → v 59 → ¬v 53 → v 202 → ¬v 51 → ¬v 81 → ¬v 62 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  have b0 : v 192 := Classical.byContradiction fun u => h.c1295 a4 a0 a9 a8 u
  have b1 : v 181 := Classical.byContradiction fun u => h.c1162 a7 a5 a0 a1 u
  exact h.c1624 a3 b1 a2 b0 a6

private theorem c1924 : v 70 → v 183 → v 180 → v 59 → ¬v 53 → ¬v 31 → v 202 → ¬v 51 → ¬v 81 → ¬v 62 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  have b0 : v 24 := Classical.byContradiction fun u => h.c1662 u
  have b1 : v 25 := Classical.byContradiction fun u => h.c1663 u
  have b2 : v 15 := Classical.byContradiction fun u => h.c1653 u
  have b3 : v 28 := Classical.byContradiction fun u => h.c1666 u
  have b4 : v 18 := Classical.byContradiction fun u => h.c1656 u
  have b5 : v 17 := Classical.byContradiction fun u => h.c1655 u
  have b6 : v 126 := Classical.byContradiction fun u => h.c504 b2 b5 b0 a0 u
  have b7 : ¬v 60 := fun u => c1923 h u a0 a1 a2 a3 a4 a6 a7 a8 a9
  have b8 : v 83 := Classical.byContradiction fun u => c1807 h b7 a5 u
  have b9 : v 139 := Classical.byContradiction fun u => h.c660 b0 b1 b3 b8 u
  have b10 : v 71 := Classical.byContradiction fun u => h.c1431 a0 u b8
  have b11 : v 74 := Classical.byContradiction fun u => h.c1433 a0 u b8
  have b12 : v 204 := Classical.byContradiction fun u => h.c1440 a0 b10 b11 b8 u
  have b13 : v 127 := Classical.byContradiction fun u => h.c516 b2 b4 b1 b10 u
  have b14 : v 130 := Classical.byContradiction fun u => h.c552 b5 b4 b3 b11 u
  exact h.c1576 b6 b13 b14 b9 b12

private theorem c1925 : ¬v 73 → ¬v 203 → v 71 → v 69 → False := by
  intro a0 a1 a2 a3
  have b0 : ¬v 82 := fun u => h.c1421 a3 a0 u
  exact h.c1427 a3 a2 a0 b0 a1

private theorem c1926 : v 57 → v 199 → v 67 → v 183 → v 177 → v 56 → ¬v 53 → ¬v 50 → ¬v 78 → ¬v 62 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  have b0 : v 189 := Classical.byContradiction fun u => h.c1259 a5 a0 a9 a8 u
  have b1 : v 178 := Classical.byContradiction fun u => h.c1126 a7 a6 a0 a2 u
  exact h.c1621 a4 b1 a3 b0 a1

private theorem c1927 : ¬v 57 → ¬v 80 → ¬v 42 → ¬v 33 → ¬v 30 → False := by
  intro a0 a1 a2 a3 a4
  have b0 : ¬v 43 := fun u => h.c1036 a2 u a1
  have b1 : ¬v 34 := fun u => h.c770 a4 u b0
  have b2 : ¬v 49 := fun u => h.c1038 a2 u a1
  have b3 : v 171 := Classical.byContradiction fun u => h.c1041 a2 b0 b2 a1 u
  have b4 : v 148 := Classical.byContradiction fun u => h.c765 a4 a3 a2 a0 u
  have b5 : ¬v 64 := fun u => h.c1278 a0 u a1
  have b6 : ¬v 58 := fun u => h.c1276 a0 u a1
  have b7 : v 155 := Classical.byContradiction fun u => h.c849 a3 b1 b2 b5 u
  have b8 : v 149 := Classical.byContradiction fun u => h.c777 a4 b1 b0 b6 u
  have b9 : v 191 := Classical.byContradiction fun u => h.c1281 a0 b6 b5 a1 u
  exact h.c1598 b4 b8 b7 b3 b9

private theorem c1928 : ¬v 72 → v 56 → v 57 → ¬v 53 → ¬v 52 → v 66 → ¬v 78 → ¬v 62 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  have b0 : ¬v 50 := fun u => c1713 h u a5
  have b1 : v 177 := Classical.byContradiction fun u => h.c1114 b0 a4 a1 a5 u
  have b2 : v 67 := Classical.byContradiction fun u => h.c1124 a3 a2 u
  have b3 : v 183 := Classical.byContradiction fun u => h.c1185 a4 a3 a7 a0 u
  have b4 : ¬v 199 := fun u => c1926 h a2 u b2 b3 b1 a1 a3 b0 a6 a7
  exact h.c1379 a5 b2 a0 a6 b4

private theorem c1929 : v 72 → v 84 → False := by
  intro a0 a1
  have b0 : ¬v 205 := fun u => c1747 h a1 a0 u
  have b1 : v 73 := Classical.byContradiction fun u => h.c1443 a0 u a1
  have b2 : v 74 := Classical.byContradiction fun u => h.c1445 a0 u a1
  exact h.c1452 a0 b1 b2 a1 b0

private theorem c1930 : v 57 → ¬v 53 → ¬v 52 → v 66 → ¬v 78 → v 84 → False := by
  intro a0 a1 a2 a3 a4 a5
  have b0 : ¬v 72 := fun u => c1929 h u a5
  have b1 : ¬v 62 := fun u => c1855 h u a5
  have b2 : v 56 := Classical.byContradiction fun u => h.c1252 u a0 a4
  exact c1928 h b0 b2 a0 a1 a2 a3 a4 b1

private theorem c1931 : v 67 → v 68 → v 74 → v 80 → False := by
  intro a0 a1 a2 a3
  have b0 : v 28 := Classical.byContradiction fun u => h.c1666 u
  have b1 : v 18 := Classical.byContradiction fun u => h.c1656 u
  have b2 : v 22 := Classical.byContradiction fun u => h.c1660 u
  have b3 : v 21 := Classical.byContradiction fun u => h.c1659 u
  have b4 : v 17 := Classical.byContradiction fun u => h.c1655 u
  have b5 : v 14 := Classical.byContradiction fun u => h.c1652 u
  have b6 : v 124 := Classical.byContradiction fun u => h.c480 b5 b1 b2 a1 u
  have b7 : v 130 := Classical.byContradiction fun u => h.c552 b4 b1 b0 a2 u
  have b8 : v 136 := Classical.byContradiction fun u => h.c624 b3 b2 b0 a3 u
  have b9 : v 123 := Classical.byContradiction fun u => h.c468 b5 b4 b3 a0 u
  have b10 : v 201 := Classical.byContradiction fun u => h.c1404 a0 a1 a2 a3 u
  exact h.c1573 b9 b6 b7 b8 b10

private theorem c1933 : ¬v 82 → v 208 → ¬v 77 → v 80 → ¬v 75 → v 210 → v 84 → False := by
  intro a0 a1 a2 a3 a4 a5 a6
  have b0 : ¬v 81 := fun u => c1735 h a6 u a5
  have b1 : ¬v 78 := fun u => h.c1458 a4 u b0
  have b2 : v 206 := Classical.byContradiction fun u => c1715 h a4 b1 b0 u
  have b3 : ¬v 79 := fun u => h.c1470 a4 u a0
  have b4 : v 207 := Classical.byContradiction fun u => h.c1473 a4 a2 b3 a0 u
  have b5 : v 209 := Classical.byContradiction fun u => h.c1498 b1 b3 a3 a6 u
  exact h.c1638 b2 b4 a1 b5 a5

private theorem c1934 : v 82 → v 73 → v 69 → False := by
  intro a0 a1 a2
  have b0 : v 16 := Classical.byContradiction fun u => h.c1654 u
  have b1 : v 15 := Classical.byContradiction fun u => h.c1653 u
  have b2 : v 18 := Classical.byContradiction fun u => h.c1656 u
  have b3 : v 27 := Classical.byContradiction fun u => h.c1665 u
  have b4 : v 25 := Classical.byContradiction fun u => h.c1663 u
  have b5 : v 23 := Classical.byContradiction fun u => h.c1661 u
  have b6 : v 71 := Classical.byContradiction fun u => h.c1417 a2 u a1
  have b7 : v 127 := Classical.byContradiction fun u => h.c516 b1 b2 b4 b6 u
  have b8 : v 129 := Classical.byContradiction fun u => h.c540 b0 b2 b3 a1 u
  have b9 : v 125 := Classical.byContradiction fun u => h.c492 b1 b0 b5 a2 u
  have b10 : v 138 := Classical.byContradiction fun u => h.c648 b5 b4 b3 a0 u
  have b11 : v 203 := Classical.byContradiction fun u => h.c1428 a2 b6 a1 a0 u
  exact h.c1575 b9 b7 b8 b10 b11

private theorem c1935 : ¬v 82 → v 80 → v 83 → ¬v 75 → v 210 → v 84 → False := by
  intro a0 a1 a2 a3 a4 a5
  have b0 : ¬v 81 := fun u => c1735 h a5 u a4
  have b1 : ¬v 78 := fun u => h.c1458 a3 u b0
  have b2 : ¬v 76 := fun u => h.c1454 a3 u b1
  have b3 : ¬v 77 := fun u => h.c1468 a3 u a0
  have b4 : ¬v 208 := fun u => c1933 h a0 u b3 a1 a3 a4 a5
  exact h.c1486 b2 b3 a1 a2 b4

private theorem c1936 : v 82 → v 69 → False := by
  intro a0 a1
  have b0 : v 73 := Classical.byContradiction fun u => h.c1421 a1 u a0
  exact c1934 h a0 b0 a1

private theorem c1937 : ¬v 57 → ¬v 33 → ¬v 31 → ¬v 30 → ¬v 75 → v 210 → v 84 → False := by
  intro a0 a1 a2 a3 a4 a5 a6
  have b0 : ¬v 81 := fun u => c1735 h a6 u a5
  have b1 : ¬v 78 := fun u => h.c1458 a4 u b0
  have b2 : ¬v 76 := fun u => h.c1454 a4 u b1
  have b3 : v 69 := Classical.byContradiction fun u => c1920 h u a5 a6
  have b4 : ¬v 82 := fun u => c1936 h u b3
  have b5 : ¬v 60 := fun u => h.c1232 a0 u b2
  have b6 : v 83 := Classical.byContradiction fun u => c1807 h b5 a2 u
  have b7 : ¬v 42 := fun u => h.c762 a3 u a0
  have b8 : v 80 := Classical.byContradiction fun u => c1927 h a0 u b7 a1 a3
  exact c1935 h b4 b8 b6 a4 a5 a6

private theorem c1938 : v 80 → ¬v 75 → v 210 → v 84 → False := by
  intro a0 a1 a2 a3
  have b0 : ¬v 81 := fun u => c1735 h a3 u a2
  have b1 : ¬v 78 := fun u => h.c1458 a1 u b0
  have b2 : ¬v 76 := fun u => h.c1454 a1 u b1
  have b3 : v 69 := Classical.byContradiction fun u => c1920 h u a2 a3
  have b4 : ¬v 82 := fun u => c1936 h u b3
  have b5 : v 83 := Classical.byContradiction fun u => h.c1482 b2 a0 u
  exact c1935 h b4 a0 b5 a1 a2 a3

private theorem c1939 : ¬v 29 → ¬v 31 → ¬v 30 → ¬v 36 → v 40 → ¬v 50 → v 65 → ¬v 51 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  have b0 : v 55 := Classical.byContradiction fun u => h.c738 a2 a4 u
  have b1 : v 176 := Classical.byContradiction fun u => h.c1102 a5 a7 b0 a6 u
  have b2 : ¬v 35 := fun u => h.c855 u a3 a6
  have b3 : v 142 := Classical.byContradiction fun u => h.c693 a0 a1 a3 a7 u
  have b4 : v 141 := Classical.byContradiction fun u => h.c681 a0 a2 b2 a5 u
  exact c1921 h a4 b1 b4 b3 b0 a2 b2 a1 a3 a6

private theorem c1940 : ¬v 31 → ¬v 30 → ¬v 45 → ¬v 36 → ¬v 75 → v 210 → v 84 → False := by
  intro a0 a1 a2 a3 a4 a5 a6
  have b0 : ¬v 38 := fun u => h.c914 a3 u a2
  have b1 : ¬v 81 := fun u => c1735 h a6 u a5
  have b2 : v 40 := Classical.byContradiction fun u => c1922 h u a4 b1
  have b3 : v 69 := Classical.byContradiction fun u => c1920 h u a5 a6
  have b4 : v 66 := Classical.byContradiction fun u => h.c1340 u b3 a4
  have b5 : ¬v 50 := fun u => c1713 h u b4
  have b6 : v 65 := Classical.byContradiction fun u => h.c1338 u b3 a4
  have b7 : ¬v 78 := fun u => h.c1458 a4 u b1
  have b8 : ¬v 51 := fun u => c1754 h b3 u
  have b9 : ¬v 33 := fun u => h.c794 a0 u a2
  have b10 : v 57 := Classical.byContradiction fun u => c1937 h u b9 a0 a1 a4 a5 a6
  have b11 : v 29 := Classical.byContradiction fun u => c1939 h u a0 a1 a3 b2 b5 b6 b8
  have b12 : ¬v 52 := fun u => c1778 h b11 u
  have b13 : ¬v 53 := fun u => h.c713 b11 b0 u
  exact c1930 h b10 b13 b12 b4 b7 a6

private theorem c1941 : ¬v 30 → ¬v 45 → ¬v 36 → ¬v 75 → v 210 → v 84 → False := by
  intro a0 a1 a2 a3 a4 a5
  have b0 : ¬v 38 := fun u => h.c914 a2 u a1
  have b1 : ¬v 80 := fun u => c1938 h u a3 a4 a5
  have b2 : v 69 := Classical.byContradiction fun u => c1920 h u a4 a5
  have b3 : v 66 := Classical.byContradiction fun u => h.c1340 u b2 a3
  have b4 : ¬v 81 := fun u => c1735 h a5 u a4
  have b5 : ¬v 78 := fun u => h.c1458 a3 u b4
  have b6 : ¬v 51 := fun u => c1754 h b2 u
  have b7 : v 31 := Classical.byContradiction fun u => c1940 h u a0 a1 a2 a3 a4 a5
  have b8 : v 29 := Classical.byContradiction fun u => h.c688 u b7 b6
  have b9 : ¬v 52 := fun u => c1778 h b8 u
  have b10 : ¬v 53 := fun u => h.c713 b8 b0 u
  have b11 : ¬v 57 := fun u => c1930 h u b10 b9 b3 b5 a5
  have b12 : ¬v 33 := fun u => h.c760 a0 u b11
  have b13 : ¬v 42 := fun u => h.c762 a0 u b11
  exact c1927 h b11 b1 b13 b12 a0

private theorem c1942 : v 55 → v 30 → v 40 → False := by
  intro a0 a1 a2
  have b0 : v 3 := Classical.byContradiction fun u => h.c1641 u
  have b1 : v 1 := Classical.byContradiction fun u => h.c1639 u
  have b2 : v 4 := Classical.byContradiction fun u => h.c1642 u
  have b3 : v 19 := Classical.byContradiction fun u => h.c1657 u
  have b4 : v 10 := Classical.byContradiction fun u => h.c1648 u
  have b5 : v 9 := Classical.byContradiction fun u => h.c1647 u
  have b6 : v 31 := Classical.byContradiction fun u => h.c733 a1 u a2
  have b7 : v 87 := Classical.byContradiction fun u => h.c36 b1 b2 b4 b6 u
  have b8 : v 86 := Classical.byContradiction fun u => h.c24 b1 b0 b5 a1 u
  have b9 : v 96 := Classical.byContradiction fun u => h.c144 b0 b2 b3 a2 u
  have b10 : v 111 := Classical.byContradiction fun u => h.c324 b5 b4 b3 a0 u
  have b11 : v 146 := Classical.byContradiction fun u => h.c744 a1 b6 a2 a0 u
  exact h.c1518 b8 b7 b9 b10 b11

private theorem c1943 : ¬v 45 → ¬v 36 → ¬v 75 → v 210 → v 84 → False := by
  intro a0 a1 a2 a3 a4
  have b0 : v 69 := Classical.byContradiction fun u => c1920 h u a3 a4
  have b1 : v 65 := Classical.byContradiction fun u => h.c1338 u b0 a2
  have b2 : ¬v 35 := fun u => h.c855 u a1 b1
  have b3 : ¬v 81 := fun u => c1735 h a4 u a3
  have b4 : v 40 := Classical.byContradiction fun u => c1922 h u a2 b3
  have b5 : ¬v 78 := fun u => h.c1458 a2 u b3
  have b6 : ¬v 76 := fun u => h.c1454 a2 u b5
  have b7 : v 206 := Classical.byContradiction fun u => c1715 h a2 b5 b3 u
  have b8 : v 66 := Classical.byContradiction fun u => h.c1340 u b0 a2
  have b9 : ¬v 62 := fun u => c1855 h u a4
  have b10 : ¬v 38 := fun u => h.c914 a1 u a0
  have b11 : v 30 := Classical.byContradiction fun u => c1941 h u a0 a1 a2 a3 a4
  have b12 : v 29 := Classical.byContradiction fun u => h.c674 u b11 b2
  have b13 : v 31 := Classical.byContradiction fun u => h.c733 b11 u b4
  have b14 : ¬v 52 := fun u => c1778 h b12 u
  have b15 : ¬v 53 := fun u => h.c713 b12 b10 u
  have b16 : ¬v 59 := fun u => c1847 h u b13
  have b17 : ¬v 60 := fun u => h.c797 b13 a0 u
  have b18 : ¬v 57 := fun u => c1930 h u b15 b14 b8 b5 a4
  have b19 : v 192 := Classical.byContradiction fun u => h.c1293 b16 b17 b9 b3 u
  have b20 : ¬v 55 := fun u => c1942 h u b11 b4
  have b21 : ¬v 56 := fun u => h.c1216 b20 u a2
  have b22 : v 186 := Classical.byContradiction fun u => h.c1221 b20 b21 b16 a2 u
  have b23 : v 187 := Classical.byContradiction fun u => h.c1233 b20 b18 b17 b6 u
  have b24 : v 189 := Classical.byContradiction fun u => h.c1257 b21 b18 b9 b5 u
  exact h.c1628 b22 b23 b24 b19 b7

private theorem c1944 : v 30 → v 45 → ¬v 75 → ¬v 81 → ¬v 62 → False := by
  intro a0 a1 a2 a3 a4
  have b0 : v 40 := Classical.byContradiction fun u => c1922 h u a2 a3
  have b1 : ¬v 78 := fun u => h.c1458 a2 u a3
  have b2 : ¬v 76 := fun u => h.c1454 a2 u b1
  have b3 : v 206 := Classical.byContradiction fun u => c1715 h a2 b1 a3 u
  have b4 : v 31 := Classical.byContradiction fun u => h.c733 a0 u b0
  have b5 : ¬v 55 := fun u => c1942 h u a0 b0
  have b6 : ¬v 59 := fun u => c1847 h u b4
  have b7 : ¬v 60 := fun u => c1765 h b4 a1 u
  have b8 : ¬v 56 := fun u => h.c1216 b5 u a2
  have b9 : ¬v 57 := fun u => h.c1228 b5 u b2
  have b10 : v 186 := Classical.byContradiction fun u => h.c1221 b5 b8 b6 a2 u
  have b11 : v 187 := Classical.byContradiction fun u => h.c1233 b5 b9 b7 b2 u
  have b12 : v 192 := Classical.byContradiction fun u => h.c1293 b6 b7 a4 a3 u
  have b13 : v 189 := Classical.byContradiction fun u => h.c1257 b8 b9 a4 b1 u
  exact h.c1628 b10 b11 b13 b12 b3

private theorem c1945 : v 31 → v 57 → v 45 → v 66 → ¬v 78 → ¬v 51 → v 84 → False := by
  intro a0 a1 a2 a3 a4 a5 a6
  have b0 : v 29 := Classical.byContradiction fun u => h.c688 u a0 a5
  have b1 : ¬v 60 := fun u => c1765 h a0 a2 u
  have b2 : ¬v 52 := fun u => c1778 h b0 u
  have b3 : ¬v 53 := fun u => h.c1154 a5 u b1
  exact c1930 h a1 b3 b2 a3 a4 a6

private theorem c1946 : ¬v 36 → ¬v 75 → v 210 → v 84 → False := by
  intro a0 a1 a2 a3
  have b0 : ¬v 81 := fun u => c1735 h a3 u a2
  have b1 : v 40 := Classical.byContradiction fun u => c1922 h u a1 b0
  have b2 : v 69 := Classical.byContradiction fun u => c1920 h u a2 a3
  have b3 : v 66 := Classical.byContradiction fun u => h.c1340 u b2 a1
  have b4 : ¬v 50 := fun u => c1713 h u b3
  have b5 : v 65 := Classical.byContradiction fun u => h.c1338 u b2 a1
  have b6 : ¬v 78 := fun u => h.c1458 a1 u b0
  have b7 : ¬v 76 := fun u => h.c1454 a1 u b6
  have b8 : ¬v 51 := fun u => c1754 h b2 u
  have b9 : ¬v 62 := fun u => c1855 h u a3
  have b10 : v 45 := Classical.byContradiction fun u => c1943 h u a0 a1 a2 a3
  have b11 : v 42 := Classical.byContradiction fun u => h.c992 u b10 b7
  have b12 : ¬v 30 := fun u => c1944 h u b10 a1 b0 b9
  have b13 : v 57 := Classical.byContradiction fun u => h.c762 b12 b11 u
  have b14 : ¬v 31 := fun u => c1945 h u b13 b10 b3 b6 b8 a3
  have b15 : v 29 := Classical.byContradiction fun u => c1939 h u b14 b12 a0 b1 b4 b5 b8
  have b16 : ¬v 52 := fun u => c1778 h b15 u
  have b17 : ¬v 53 := fun u => h.c1178 b16 u b9
  exact c1930 h b13 b17 b16 b3 b6 a3

private theorem c1947 : v 36 → v 69 → False := by
  intro a0 a1
  have b0 : v 15 := Classical.byContradiction fun u => h.c1653 u
  have b1 : v 16 := Classical.byContradiction fun u => h.c1654 u
  have b2 : v 2 := Classical.byContradiction fun u => h.c1640 u
  have b3 : v 23 := Classical.byContradiction fun u => h.c1661 u
  have b4 : v 5 := Classical.byContradiction fun u => h.c1643 u
  have b5 : v 4 := Classical.byContradiction fun u => h.c1642 u
  have b6 : v 125 := Classical.byContradiction fun u => h.c492 b0 b1 b3 a1 u
  have b7 : v 92 := Classical.byContradiction fun u => h.c96 b2 b5 b0 a0 u
  have b8 : v 37 := Classical.byContradiction fun u => h.c903 a0 u a1
  have b9 : v 44 := Classical.byContradiction fun u => h.c905 a0 u a1
  have b10 : v 160 := Classical.byContradiction fun u => h.c912 a0 b8 b9 a1 u
  have b11 : v 93 := Classical.byContradiction fun u => h.c108 b2 b4 b1 b8 u
  have b12 : v 100 := Classical.byContradiction fun u => h.c192 b5 b4 b3 b9 u
  exact h.c1532 b7 b11 b12 b6 b10

private theorem c1948 : v 31 → ¬v 30 → v 75 → False := by
  intro a0 a1 a2
  have b0 : ¬v 59 := fun u => c1847 h u a0
  have b1 : v 55 := Classical.byContradiction fun u => h.c736 a1 a0 u
  exact h.c1217 b1 b0 a2

private theorem c1949 : v 55 → v 59 → v 75 → False := by
  intro a0 a1 a2
  have b0 : v 56 := Classical.byContradiction fun u => h.c1215 a0 u a2
  exact c1857 h a0 b0 a1 a2

private theorem c1950 : ¬v 52 → v 66 → v 57 → ¬v 78 → v 84 → False := by
  intro a0 a1 a2 a3 a4
  have b0 : ¬v 62 := fun u => c1855 h u a4
  have b1 : ¬v 53 := fun u => h.c1178 a0 u b0
  exact c1930 h a2 b1 a0 a1 a3 a4

private theorem c1951 : v 66 → v 57 → v 45 → ¬v 78 → ¬v 55 → ¬v 31 → ¬v 30 → v 69 → v 84 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  have b0 : ¬v 40 := fun u => h.c740 a5 u a4
  have b1 : v 76 := Classical.byContradiction fun u => h.c990 b0 a2 u
  have b2 : ¬v 36 := fun u => c1947 h u a7
  have b3 : v 70 := Classical.byContradiction fun u => h.c918 b2 a2 u
  have b4 : v 146 := Classical.byContradiction fun u => h.c741 a6 a5 b0 a4 u
  have b5 : ¬v 51 := fun u => c1754 h a7 u
  have b6 : ¬v 50 := fun u => c1713 h u a0
  have b7 : ¬v 35 := fun u => h.c680 a6 u b6
  have b8 : v 67 := Classical.byContradiction fun u => h.c1122 b6 a1 u
  have b9 : ¬v 65 := fun u => c1743 h u b1 b8 b3
  have b10 : v 156 := Classical.byContradiction fun u => h.c861 b7 b2 b0 b9 u
  have b11 : v 176 := Classical.byContradiction fun u => h.c1101 b6 b5 a4 b9 u
  have b12 : v 52 := Classical.byContradiction fun u => c1950 h u a0 a1 a3 a8
  have b13 : ¬v 29 := fun u => c1778 h u b12
  have b14 : v 142 := Classical.byContradiction fun u => h.c693 b13 a5 b2 b5 u
  have b15 : v 141 := Classical.byContradiction fun u => h.c681 b13 a6 b7 b6 u
  exact h.c1583 b15 b14 b4 b10 b11

private theorem c1952 : ¬v 66 → v 202 → v 76 → v 70 → ¬v 78 → v 75 → v 69 → ¬v 72 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  have b0 : v 206 := Classical.byContradiction fun u => c1900 h a6 a5 a4 u
  have b1 : ¬v 67 := fun u => h.c1370 a0 u a7
  have b2 : v 196 := Classical.byContradiction fun u => c1697 h a0 a5 a6 u
  have b3 : ¬v 65 := fun u => h.c1335 u a0 a5
  have b4 : v 199 := Classical.byContradiction fun u => h.c1377 a0 b1 a7 a4 u
  have b5 : v 197 := Classical.byContradiction fun u => h.c1354 b3 b1 a3 a2 u
  exact h.c1633 b2 b5 b4 a1 b0

private theorem c1953 : v 45 → ¬v 78 → ¬v 55 → ¬v 30 → v 210 → v 84 → False := by
  intro a0 a1 a2 a3 a4 a5
  have b0 : v 69 := Classical.byContradiction fun u => c1920 h u a4 a5
  have b1 : ¬v 36 := fun u => c1947 h u b0
  have b2 : v 75 := Classical.byContradiction fun u => c1946 h b1 u a4 a5
  have b3 : ¬v 31 := fun u => c1948 h u a3 b2
  have b4 : ¬v 40 := fun u => h.c740 b3 u a2
  have b5 : v 146 := Classical.byContradiction fun u => h.c741 a3 b3 b4 a2 u
  have b6 : ¬v 81 := fun u => c1735 h a5 u a4
  have b7 : ¬v 72 := fun u => c1929 h u a5
  have b8 : v 70 := Classical.byContradiction fun u => h.c918 b1 a0 u
  have b9 : v 76 := Classical.byContradiction fun u => h.c990 b4 a0 u
  have b10 : v 60 := Classical.byContradiction fun u => h.c798 b3 a0 u
  have b11 : v 202 := Classical.byContradiction fun u => h.c1415 b0 b8 b7 b6 u
  have b12 : v 66 := Classical.byContradiction fun u => c1952 h u b11 b9 b8 a1 b2 b0 b7
  have b13 : ¬v 57 := fun u => c1951 h b12 u a0 a1 a2 b3 a3 b0 a5
  have b14 : v 187 := Classical.byContradiction fun u => h.c1234 a2 b13 b10 b9 u
  have b15 : ¬v 33 := fun u => h.c760 a3 u b13
  have b16 : ¬v 42 := fun u => h.c762 a3 u b13
  have b17 : v 151 := Classical.byContradiction fun u => h.c802 b3 b15 a0 b10 u
  have b18 : v 148 := Classical.byContradiction fun u => h.c765 a3 b15 b16 b13 u
  have b19 : v 167 := Classical.byContradiction fun u => h.c994 b4 b16 a0 b9 u
  exact h.c1594 b5 b18 b17 b19 b14

private theorem c1955 : v 67 → v 80 → False := by
  intro a0 a1
  have b0 : v 68 := Classical.byContradiction fun u => h.c1395 a0 u a1
  have b1 : v 74 := Classical.byContradiction fun u => h.c1397 a0 u a1
  exact c1931 h a0 b0 b1 a1

private theorem c1956 : v 70 → v 180 → v 183 → ¬v 53 → v 59 → ¬v 31 → v 210 → v 84 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  have b0 : v 69 := Classical.byContradiction fun u => c1920 h u a6 a7
  have b1 : ¬v 51 := fun u => c1754 h b0 u
  have b2 : ¬v 81 := fun u => c1735 h a7 u a6
  have b3 : ¬v 72 := fun u => c1929 h u a7
  have b4 : ¬v 62 := fun u => c1855 h u a7
  have b5 : v 202 := Classical.byContradiction fun u => h.c1415 b0 a0 b3 b2 u
  exact c1924 h a0 a2 a1 a4 a3 a5 b5 b1 b2 b4

private theorem c1957 : v 76 → v 83 → v 209 → ¬v 79 → v 80 → v 206 → v 75 → ¬v 82 → v 210 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  have b0 : v 77 := Classical.byContradiction fun u => h.c1477 a0 u a4
  have b1 : v 207 := Classical.byContradiction fun u => h.c1475 a6 b0 a3 a7 u
  have b2 : ¬v 208 := fun u => h.c1638 a5 b1 u a2 a8
  exact c1913 h a1 a0 b2

private theorem c1958 : ¬v 50 → v 80 → v 148 → ¬v 57 → ¬v 45 → v 56 → v 146 → v 59 → ¬v 31 → v 37 → v 210 → v 84 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
  have b0 : ¬v 67 := fun u => c1955 h u a1
  have b1 : v 69 := Classical.byContradiction fun u => c1920 h u a10 a11
  have b2 : ¬v 36 := fun u => c1947 h u b1
  have b3 : v 75 := Classical.byContradiction fun u => c1946 h b2 u a10 a11
  have b4 : ¬v 55 := fun u => c1949 h u a7 b3
  have b5 : ¬v 40 := fun u => h.c740 a8 u b4
  have b6 : ¬v 42 := fun u => h.c986 b5 u a4
  have b7 : ¬v 33 := fun u => h.c794 a8 u a4
  have b8 : ¬v 62 := fun u => c1855 h u a11
  have b9 : ¬v 78 := fun u => h.c1253 a5 b8 u
  have b10 : v 206 := Classical.byContradiction fun u => c1900 h b1 b3 b9 u
  have b11 : ¬v 82 := fun u => c1936 h u b1
  have b12 : ¬v 51 := fun u => c1754 h b1 u
  have b13 : ¬v 72 := fun u => c1929 h u a11
  have b14 : ¬v 53 := fun u => h.c1118 a0 u a3
  have b15 : v 29 := Classical.byContradiction fun u => c1909 h b0 a0 u
  have b16 : ¬v 52 := fun u => c1778 h b15 u
  have b17 : v 32 := Classical.byContradiction fun u => h.c697 b15 u a9
  have b18 : v 183 := Classical.byContradiction fun u => h.c1185 b16 b14 b8 b13 u
  have b19 : v 180 := Classical.byContradiction fun u => h.c1150 b12 b16 a7 b1 u
  have b20 : ¬v 63 := fun u => c1849 h b17 u
  have b21 : ¬v 70 := fun u => c1956 h u b19 b18 b14 a7 a8 a10 a11
  have b22 : ¬v 79 := fun u => h.c1265 a5 b20 u
  have b23 : ¬v 60 := fun u => h.c1158 b12 u b21
  have b24 : v 209 := Classical.byContradiction fun u => h.c1498 b9 b22 a1 a11 u
  have b25 : v 83 := Classical.byContradiction fun u => c1807 h b23 a8 u
  have b26 : v 151 := Classical.byContradiction fun u => h.c801 a8 b7 a4 b23 u
  have b27 : ¬v 76 := fun u => c1957 h u b25 b24 b22 a1 b10 b3 b11 a10
  have b28 : v 187 := Classical.byContradiction fun u => h.c1233 b4 a3 b23 b27 u
  have b29 : v 167 := Classical.byContradiction fun u => h.c993 b5 b6 a4 b27 u
  exact h.c1594 a6 a2 b26 b29 b28

private theorem c1959 : v 50 → ¬v 78 → v 75 → v 69 → ¬v 81 → ¬v 72 → False := by
  intro a0 a1 a2 a3 a4 a5
  have b0 : ¬v 51 := fun u => c1754 h a3 u
  have b1 : ¬v 66 := fun u => c1713 h a0 u
  have b2 : ¬v 65 := fun u => h.c1095 a0 b0 u
  have b3 : ¬v 29 := fun u => c1788 h u a0
  have b4 : v 70 := Classical.byContradiction fun u => c1783 h b3 b0 u
  have b5 : v 76 := Classical.byContradiction fun u => h.c1350 b2 b4 u
  have b6 : v 202 := Classical.byContradiction fun u => h.c1415 a3 b4 a5 a4 u
  exact c1952 h b1 b6 b5 b4 a1 a2 a3 a5

private theorem c1960 : ¬v 57 → v 56 → v 59 → ¬v 30 → v 37 → v 210 → v 84 → False := by
  intro a0 a1 a2 a3 a4 a5 a6
  have b0 : ¬v 72 := fun u => c1929 h u a6
  have b1 : ¬v 81 := fun u => c1735 h a6 u a5
  have b2 : v 69 := Classical.byContradiction fun u => c1920 h u a5 a6
  have b3 : ¬v 36 := fun u => c1947 h u b2
  have b4 : v 75 := Classical.byContradiction fun u => c1946 h b3 u a5 a6
  have b5 : ¬v 62 := fun u => c1855 h u a6
  have b6 : ¬v 78 := fun u => h.c1253 a1 b5 u
  have b7 : ¬v 50 := fun u => c1959 h u b6 b4 b2 b1 b0
  have b8 : ¬v 31 := fun u => c1948 h u a3 b4
  have b9 : ¬v 55 := fun u => c1949 h u a2 b4
  have b10 : ¬v 40 := fun u => h.c740 b8 u b9
  have b11 : ¬v 45 := fun u => c1953 h u b6 b9 a3 a5 a6
  have b12 : ¬v 42 := fun u => h.c986 b10 u b11
  have b13 : ¬v 33 := fun u => h.c794 b8 u b11
  have b14 : v 146 := Classical.byContradiction fun u => h.c741 a3 b8 b10 b9 u
  have b15 : v 148 := Classical.byContradiction fun u => h.c765 a3 b13 b12 a0 u
  have b16 : v 80 := Classical.byContradiction fun u => c1927 h a0 u b12 b13 a3
  exact c1958 h b7 b16 b15 a0 b11 a1 b14 a2 b8 a4 a5 a6

private theorem c1961 : v 56 → v 59 → ¬v 30 → v 37 → v 210 → v 84 → False := by
  intro a0 a1 a2 a3 a4 a5
  have b0 : v 69 := Classical.byContradiction fun u => c1920 h u a4 a5
  have b1 : ¬v 36 := fun u => c1947 h u b0
  have b2 : v 75 := Classical.byContradiction fun u => c1946 h b1 u a4 a5
  have b3 : ¬v 31 := fun u => c1948 h u a2 b2
  have b4 : ¬v 55 := fun u => c1949 h u a1 b2
  have b5 : ¬v 40 := fun u => h.c740 b3 u b4
  have b6 : v 146 := Classical.byContradiction fun u => h.c741 a2 b3 b5 b4 u
  have b7 : ¬v 51 := fun u => c1754 h b0 u
  have b8 : ¬v 81 := fun u => c1735 h a5 u a4
  have b9 : ¬v 72 := fun u => c1929 h u a5
  have b10 : ¬v 62 := fun u => c1855 h u a5
  have b11 : ¬v 78 := fun u => h.c1253 a0 b10 u
  have b12 : ¬v 50 := fun u => c1959 h u b11 b2 b0 b8 b9
  have b13 : v 66 := Classical.byContradiction fun u => h.c1110 b12 a0 u
  have b14 : ¬v 35 := fun u => h.c680 a2 u b12
  have b15 : v 57 := Classical.byContradiction fun u => c1960 h u a0 a1 a2 a3 a4 a5
  have b16 : v 76 := Classical.byContradiction fun u => h.c1228 b4 b15 u
  have b17 : v 60 := Classical.byContradiction fun u => h.c1231 b15 u b16
  have b18 : v 52 := Classical.byContradiction fun u => c1950 h u b13 b15 b11 a5
  have b19 : v 67 := Classical.byContradiction fun u => h.c1122 b12 b15 u
  have b20 : v 70 := Classical.byContradiction fun u => h.c1158 b7 b17 u
  have b21 : ¬v 29 := fun u => c1778 h u b18
  have b22 : ¬v 65 := fun u => c1743 h u b16 b19 b20
  have b23 : v 142 := Classical.byContradiction fun u => h.c693 b21 b3 b1 b7 u
  have b24 : v 141 := Classical.byContradiction fun u => h.c681 b21 a2 b14 b12 u
  have b25 : v 156 := Classical.byContradiction fun u => h.c861 b14 b1 b5 b22 u
  have b26 : v 176 := Classical.byContradiction fun u => h.c1101 b12 b7 b4 b22 u
  exact h.c1583 b24 b23 b6 b25 b26

private theorem c1962 : ¬v 30 → v 37 → v 44 → v 210 → v 84 → False := by
  intro a0 a1 a2 a3 a4
  have b0 : v 69 := Classical.byContradiction fun u => c1920 h u a3 a4
  have b1 : ¬v 36 := fun u => c1947 h u b0
  have b2 : v 75 := Classical.byContradiction fun u => c1946 h b1 u a3 a4
  have b3 : ¬v 31 := fun u => c1948 h u a0 b2
  have b4 : v 59 := Classical.byContradiction fun u => h.c786 b3 a2 u
  have b5 : ¬v 55 := fun u => c1949 h u b4 b2
  have b6 : ¬v 40 := fun u => h.c740 b3 u b5
  have b7 : v 146 := Classical.byContradiction fun u => h.c741 a0 b3 b6 b5 u
  have b8 : ¬v 56 := fun u => c1961 h u b4 a0 a1 a3 a4
  have b9 : ¬v 32 := fun u => h.c748 a0 u b8
  have b10 : ¬v 41 := fun u => h.c750 a0 u b8
  have b11 : v 147 := Classical.byContradiction fun u => h.c753 a0 b9 b10 b8 u
  have b12 : v 186 := Classical.byContradiction fun u => h.c1222 b5 b8 b4 b2 u
  have b13 : v 150 := Classical.byContradiction fun u => h.c790 b3 b9 a2 b4 u
  have b14 : v 166 := Classical.byContradiction fun u => h.c982 b6 b10 a2 b2 u
  exact h.c1593 b7 b11 b13 b14 b12

private theorem c1964 : v 30 → ¬v 86 → False := by
  intro a0 a1
  have b0 : v 1 := Classical.byContradiction fun u => h.c1639 u
  have b1 : v 3 := Classical.byContradiction fun u => h.c1641 u
  have b2 : v 9 := Classical.byContradiction fun u => h.c1647 u
  exact h.c24 b0 b1 b2 a0 a1

private theorem c1966 : v 32 → ¬v 88 → False := by
  intro a0 a1
  have b0 : v 1 := Classical.byContradiction fun u => h.c1639 u
  have b1 : v 5 := Classical.byContradiction fun u => h.c1643 u
  have b2 : v 11 := Classical.byContradiction fun u => h.c1649 u
  exact h.c48 b0 b1 b2 a0 a1

private theorem c1969 : v 35 → ¬v 91 → False := by
  intro a0 a1
  have b0 : v 2 := Classical.byContradiction fun u => h.c1640 u
  have b1 : v 3 := Classical.byContradiction fun u => h.c1641 u
  have b2 : v 14 := Classical.byContradiction fun u => h.c1652 u
  exact h.c84 b0 b1 b2 a0 a1

private theorem c1970 : v 36 → ¬v 92 → False := by
  intro a0 a1
  have b0 : v 2 := Classical.byContradiction fun u => h.c1640 u
  have b1 : v 4 := Classical.byContradiction fun u => h.c1642 u
  have b2 : v 15 := Classical.byContradiction fun u => h.c1653 u
  exact h.c96 b0 b1 b2 a0 a1

private theorem c1971 : v 37 → ¬v 93 → False := by
  intro a0 a1
  have b0 : v 2 := Classical.byContradiction fun u => h.c1640 u
  have b1 : v 5 := Classical.byContradiction fun u => h.c1643 u
  have b2 : v 16 := Classical.byContradiction fun u => h.c1654 u
  exact h.c108 b0 b1 b2 a0 a1

private theorem c1974 : v 40 → ¬v 96 → False := by
  intro a0 a1
  have b0 : v 3 := Classical.byContradiction fun u => h.c1641 u
  have b1 : v 4 := Classical.byContradiction fun u => h.c1642 u
  have b2 : v 19 := Classical.byContradiction fun u => h.c1657 u
  exact h.c144 b0 b1 b2 a0 a1

private theorem c1975 : v 41 → ¬v 97 → False := by
  intro a0 a1
  have b0 : v 3 := Classical.byContradiction fun u => h.c1641 u
  have b1 : v 5 := Classical.byContradiction fun u => h.c1643 u
  have b2 : v 20 := Classical.byContradiction fun u => h.c1658 u
  exact h.c156 b0 b1 b2 a0 a1

private theorem c1990 : v 56 → ¬v 112 → False := by
  intro a0 a1
  have b0 : v 9 := Classical.byContradiction fun u => h.c1647 u
  have b1 : v 11 := Classical.byContradiction fun u => h.c1649 u
  have b2 : v 20 := Classical.byContradiction fun u => h.c1658 u
  exact h.c336 b0 b1 b2 a0 a1

private theorem c1991 : v 57 → ¬v 113 → False := by
  intro a0 a1
  have b0 : v 9 := Classical.byContradiction fun u => h.c1647 u
  have b1 : v 12 := Classical.byContradiction fun u => h.c1650 u
  have b2 : v 21 := Classical.byContradiction fun u => h.c1659 u
  exact h.c348 b0 b1 b2 a0 a1

private theorem c1996 : v 62 → ¬v 118 → False := by
  intro a0 a1
  have b0 : v 11 := Classical.byContradiction fun u => h.c1649 u
  have b1 : v 12 := Classical.byContradiction fun u => h.c1650 u
  have b2 : v 26 := Classical.byContradiction fun u => h.c1664 u
  exact h.c408 b0 b1 b2 a0 a1

private theorem c1999 : v 65 → ¬v 121 → False := by
  intro a0 a1
  have b0 : v 14 := Classical.byContradiction fun u => h.c1652 u
  have b1 : v 15 := Classical.byContradiction fun u => h.c1653 u
  have b2 : v 19 := Classical.byContradiction fun u => h.c1657 u
  exact h.c444 b0 b1 b2 a0 a1

private theorem c2000 : v 66 → ¬v 122 → False := by
  intro a0 a1
  have b0 : v 14 := Classical.byContradiction fun u => h.c1652 u
  have b1 : v 16 := Classical.byContradiction fun u => h.c1654 u
  have b2 : v 20 := Classical.byContradiction fun u => h.c1658 u
  exact h.c456 b0 b1 b2 a0 a1

private theorem c2003 : v 69 → ¬v 125 → False := by
  intro a0 a1
  have b0 : v 15 := Classical.byContradiction fun u => h.c1653 u
  have b1 : v 16 := Classical.byContradiction fun u => h.c1654 u
  have b2 : v 23 := Classical.byContradiction fun u => h.c1661 u
  exact h.c492 b0 b1 b2 a0 a1

private theorem c2004 : v 70 → ¬v 126 → False := by
  intro a0 a1
  have b0 : v 15 := Classical.byContradiction fun u => h.c1653 u
  have b1 : v 17 := Classical.byContradiction fun u => h.c1655 u
  have b2 : v 24 := Classical.byContradiction fun u => h.c1662 u
  exact h.c504 b0 b1 b2 a0 a1

private theorem c2005 : v 71 → ¬v 127 → False := by
  intro a0 a1
  have b0 : v 15 := Classical.byContradiction fun u => h.c1653 u
  have b1 : v 18 := Classical.byContradiction fun u => h.c1656 u
  have b2 : v 25 := Classical.byContradiction fun u => h.c1663 u
  exact h.c516 b0 b1 b2 a0 a1

private theorem c2006 : v 72 → ¬v 128 → False := by
  intro a0 a1
  have b0 : v 16 := Classical.byContradiction fun u => h.c1654 u
  have b1 : v 17 := Classical.byContradiction fun u => h.c1655 u
  have b2 : v 26 := Classical.byContradiction fun u => h.c1664 u
  exact h.c528 b0 b1 b2 a0 a1

private theorem c2008 : v 74 → ¬v 130 → False := by
  intro a0 a1
  have b0 : v 17 := Classical.byContradiction fun u => h.c1655 u
  have b1 : v 18 := Classical.byContradiction fun u => h.c1656 u
  have b2 : v 28 := Classical.byContradiction fun u => h.c1666 u
  exact h.c552 b0 b1 b2 a0 a1

private theorem c2009 : v 75 → ¬v 131 → False := by
  intro a0 a1
  have b0 : v 19 := Classical.byContradiction fun u => h.c1657 u
  have b1 : v 20 := Classical.byContradiction fun u => h.c1658 u
  have b2 : v 23 := Classical.byContradiction fun u => h.c1661 u
  exact h.c564 b0 b1 b2 a0 a1

private theorem c2010 : v 76 → ¬v 132 → False := by
  intro a0 a1
  have b0 : v 19 := Classical.byContradiction fun u => h.c1657 u
  have b1 : v 21 := Classical.byContradiction fun u => h.c1659 u
  have b2 : v 24 := Classical.byContradiction fun u => h.c1662 u
  exact h.c576 b0 b1 b2 a0 a1

private theorem c2011 : v 77 → ¬v 133 → False := by
  intro a0 a1
  have b0 : v 19 := Classical.byContradiction fun u => h.c1657 u
  have b1 : v 22 := Classical.byContradiction fun u => h.c1660 u
  have b2 : v 25 := Classical.byContradiction fun u => h.c1663 u
  exact h.c588 b0 b1 b2 a0 a1

private theorem c2012 : v 78 → ¬v 134 → False := by
  intro a0 a1
  have b0 : v 20 := Classical.byContradiction fun u => h.c1658 u
  have b1 : v 21 := Classical.byContradiction fun u => h.c1659 u
  have b2 : v 26 := Classical.byContradiction fun u => h.c1664 u
  exact h.c600 b0 b1 b2 a0 a1

private theorem c2013 : v 79 → ¬v 135 → False := by
  intro a0 a1
  have b0 : v 20 := Classical.byContradiction fun u => h.c1658 u
  have b1 : v 22 := Classical.byContradiction fun u => h.c1660 u
  have b2 : v 27 := Classical.byContradiction fun u => h.c1665 u
  exact h.c612 b0 b1 b2 a0 a1

private theorem c2015 : v 81 → ¬v 137 → False := by
  intro a0 a1
  have b0 : v 23 := Classical.byContradiction fun u => h.c1661 u
  have b1 : v 24 := Classical.byContradiction fun u => h.c1662 u
  have b2 : v 26 := Classical.byContradiction fun u => h.c1664 u
  exact h.c636 b0 b1 b2 a0 a1

private theorem c2016 : v 82 → ¬v 138 → False := by
  intro a0 a1
  have b0 : v 23 := Classical.byContradiction fun u => h.c1661 u
  have b1 : v 25 := Classical.byContradiction fun u => h.c1663 u
  have b2 : v 27 := Classical.byContradiction fun u => h.c1665 u
  exact h.c648 b0 b1 b2 a0 a1

private theorem c2017 : v 83 → ¬v 139 → False := by
  intro a0 a1
  have b0 : v 24 := Classical.byContradiction fun u => h.c1662 u
  have b1 : v 25 := Classical.byContradiction fun u => h.c1663 u
  have b2 : v 28 := Classical.byContradiction fun u => h.c1666 u
  exact h.c660 b0 b1 b2 a0 a1

private theorem c2019 : v 78 → v 84 → False := by
  intro a0 a1
  have b0 : ¬v 209 := fun u => c1750 h a1 a0 u
  exact c1916 h a0 b0 a1

private theorem c2020 : ¬v 66 → v 180 → ¬v 52 → v 186 → ¬v 50 → v 75 → v 69 → False := by
  intro a0 a1 a2 a3 a4 a5 a6
  have b0 : ¬v 51 := fun u => c1754 h a6 u
  have b1 : v 196 := Classical.byContradiction fun u => c1697 h a0 a5 a6 u
  have b2 : ¬v 65 := fun u => h.c1335 u a0 a5
  exact c1744 h a4 a3 b2 a1 a2 b0 a0 b1

private theorem c2021 : v 76 → v 83 → False := by
  intro a0 a1
  have b0 : ¬v 208 := fun u => c1829 h a1 a0 u
  exact c1913 h a1 a0 b0

private theorem c2022 : ¬v 65 → ¬v 76 → ¬v 70 → ¬v 50 → False := by
  intro a0 a1 a2 a3
  have b0 : ¬v 67 := fun u => h.c1346 a0 u a2
  have b1 : ¬v 197 := fun u => c1717 h a1 u a0 a3
  exact h.c1353 a0 b0 a2 a1 b1

private theorem c2023 : ¬v 56 → v 59 → ¬v 55 → ¬v 31 → v 210 → v 84 → False := by
  intro a0 a1 a2 a3 a4 a5
  have b0 : ¬v 72 := fun u => c1929 h u a5
  have b1 : ¬v 81 := fun u => c1735 h a5 u a4
  have b2 : v 69 := Classical.byContradiction fun u => c1920 h u a4 a5
  have b3 : ¬v 36 := fun u => c1947 h u b2
  have b4 : v 75 := Classical.byContradiction fun u => c1946 h b3 u a4 a5
  have b5 : ¬v 78 := fun u => c2019 h u a5
  have b6 : ¬v 50 := fun u => c1959 h u b5 b4 b2 b1 b0
  have b7 : v 131 := Classical.byContradiction fun u => c2009 h b4 u
  have b8 : ¬v 51 := fun u => c1754 h b2 u
  have b9 : v 125 := Classical.byContradiction fun u => c2003 h b2 u
  have b10 : ¬v 62 := fun u => c1855 h u a5
  have b11 : ¬v 57 := fun u => h.c1250 a0 u b10
  have b12 : v 186 := Classical.byContradiction fun u => h.c1222 a2 a0 a1 b4 u
  have b13 : ¬v 52 := fun u => h.c1106 b6 u a0
  have b14 : ¬v 53 := fun u => h.c1118 b6 u b11
  have b15 : v 183 := Classical.byContradiction fun u => h.c1185 b13 b14 b10 b0 u
  have b16 : v 180 := Classical.byContradiction fun u => h.c1150 b8 b13 a1 b2 u
  have b17 : ¬v 70 := fun u => c1956 h u b16 b15 b14 a1 a3 a4 a5
  have b18 : ¬v 60 := fun u => h.c1158 b8 u b17
  have b19 : v 83 := Classical.byContradiction fun u => c1807 h b18 a3 u
  have b20 : v 66 := Classical.byContradiction fun u => c2020 h u b16 b13 b12 b6 b4 b2
  have b21 : v 122 := Classical.byContradiction fun u => c2000 h b20 u
  have b22 : ¬v 76 := fun u => c2021 h u b19
  have b23 : v 65 := Classical.byContradiction fun u => c2022 h u b22 b17 b6
  have b24 : v 121 := Classical.byContradiction fun u => c1999 h b23 u
  have b25 : v 196 := Classical.byContradiction fun u => h.c1344 b23 b20 b2 b4 u
  exact h.c1568 b24 b21 b9 b7 b25

private theorem c2024 : v 56 → v 32 → v 30 → False := by
  intro a0 a1 a2
  have b0 : v 88 := Classical.byContradiction fun u => c1966 h a1 u
  have b1 : v 86 := Classical.byContradiction fun u => c1964 h a2 u
  have b2 : v 112 := Classical.byContradiction fun u => c1990 h a0 u
  have b3 : v 41 := Classical.byContradiction fun u => h.c749 a2 u a0
  have b4 : v 147 := Classical.byContradiction fun u => h.c756 a2 a1 b3 a0 u
  have b5 : v 97 := Classical.byContradiction fun u => c1975 h b3 u
  exact h.c1519 b1 b0 b5 b2 b4

private theorem c2025 : ¬v 31 → ¬v 56 → v 44 → v 210 → v 84 → False := by
  intro a0 a1 a2 a3 a4
  have b0 : v 69 := Classical.byContradiction fun u => c1920 h u a3 a4
  have b1 : ¬v 36 := fun u => c1947 h u b0
  have b2 : v 75 := Classical.byContradiction fun u => c1946 h b1 u a3 a4
  have b3 : ¬v 55 := fun u => h.c1215 u a1 b2
  have b4 : v 59 := Classical.byContradiction fun u => h.c786 a0 a2 u
  exact c2023 h a1 b4 b3 a0 a3 a4

private theorem c2026 : v 65 → v 75 → v 69 → False := by
  intro a0 a1 a2
  have b0 : v 131 := Classical.byContradiction fun u => c2009 h a1 u
  have b1 : v 125 := Classical.byContradiction fun u => c2003 h a2 u
  have b2 : v 121 := Classical.byContradiction fun u => c1999 h a0 u
  have b3 : v 66 := Classical.byContradiction fun u => h.c1333 a0 u a2
  have b4 : v 196 := Classical.byContradiction fun u => h.c1344 a0 b3 a2 a1 u
  have b5 : v 122 := Classical.byContradiction fun u => c2000 h b3 u
  exact h.c1568 b2 b5 b1 b0 b4

private theorem c2027 : ¬v 65 → ¬v 76 → ¬v 50 → False := by
  intro a0 a1 a2
  have b0 : v 70 := Classical.byContradiction fun u => c2022 h a0 a1 u a2
  exact h.c1350 a0 b0 a1

private theorem c2028 : ¬v 35 → v 146 → v 176 → v 142 → v 30 → ¬v 65 → ¬v 50 → ¬v 36 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  have b0 : v 29 := Classical.byContradiction fun u => h.c676 u a4 a6
  have b1 : ¬v 40 := fun u => h.c860 a7 u a5
  have b2 : v 141 := Classical.byContradiction fun u => h.c683 b0 a4 a0 a6 u
  have b3 : v 156 := Classical.byContradiction fun u => h.c861 a0 a7 b1 a5 u
  exact h.c1583 b2 a3 a1 b3 a2

private theorem c2029 : v 66 → v 41 → v 35 → v 37 → False := by
  intro a0 a1 a2 a3
  have b0 : v 97 := Classical.byContradiction fun u => c1975 h a1 u
  have b1 : v 91 := Classical.byContradiction fun u => c1969 h a2 u
  have b2 : v 93 := Classical.byContradiction fun u => c1971 h a3 u
  have b3 : v 122 := Classical.byContradiction fun u => c2000 h a0 u
  have b4 : v 157 := Classical.byContradiction fun u => h.c876 a2 a3 a1 a0 u
  exact h.c1529 b1 b2 b0 b3 b4

private theorem c2030 : ¬v 66 → ¬v 56 → ¬v 52 → ¬v 50 → v 84 → False := by
  intro a0 a1 a2 a3 a4
  have b0 : ¬v 78 := fun u => c2019 h u a4
  have b1 : ¬v 62 := fun u => c1855 h u a4
  have b2 : ¬v 57 := fun u => h.c1250 a1 u b1
  have b3 : v 189 := Classical.byContradiction fun u => h.c1257 a1 b2 b1 b0 u
  have b4 : ¬v 53 := fun u => h.c1178 a2 u b1
  have b5 : ¬v 72 := fun u => c1929 h u a4
  have b6 : v 183 := Classical.byContradiction fun u => h.c1185 a2 b4 b1 b5 u
  have b7 : ¬v 67 := fun u => h.c1370 a0 u b5
  have b8 : v 177 := Classical.byContradiction fun u => h.c1113 a3 a2 a1 a0 u
  have b9 : v 199 := Classical.byContradiction fun u => h.c1377 a0 b7 b5 b0 u
  have b10 : v 178 := Classical.byContradiction fun u => h.c1125 a3 b4 b2 b7 u
  exact h.c1621 b8 b10 b6 b3 b9

private theorem c2031 : v 37 → v 44 → v 210 → v 84 → False := by
  intro a0 a1 a2 a3
  have b0 : v 69 := Classical.byContradiction fun u => c1920 h u a2 a3
  have b1 : ¬v 36 := fun u => c1947 h u b0
  have b2 : v 75 := Classical.byContradiction fun u => c1946 h b1 u a2 a3
  have b3 : ¬v 65 := fun u => c2026 h u b2 b0
  have b4 : ¬v 40 := fun u => h.c860 b1 u b3
  have b5 : ¬v 72 := fun u => c1929 h u a3
  have b6 : ¬v 81 := fun u => c1735 h a3 u a2
  have b7 : ¬v 78 := fun u => c2019 h u a3
  have b8 : ¬v 50 := fun u => c1959 h u b7 b2 b0 b6 b5
  have b9 : ¬v 51 := fun u => c1754 h b0 u
  have b10 : v 30 := Classical.byContradiction fun u => c1962 h u a0 a1 a2 a3
  have b11 : v 29 := Classical.byContradiction fun u => h.c676 u b10 b8
  have b12 : ¬v 52 := fun u => c1778 h b11 u
  have b13 : v 32 := Classical.byContradiction fun u => h.c697 b11 u a0
  have b14 : ¬v 56 := fun u => c2024 h u b13 b10
  have b15 : ¬v 55 := fun u => h.c1215 u b14 b2
  have b16 : v 31 := Classical.byContradiction fun u => c2025 h u b14 a1 a2 a3
  have b17 : v 142 := Classical.byContradiction fun u => h.c695 b11 b16 b1 b9 u
  have b18 : v 176 := Classical.byContradiction fun u => h.c1101 b8 b9 b15 b3 u
  have b19 : v 146 := Classical.byContradiction fun u => h.c743 b10 b16 b4 b15 u
  have b20 : v 35 := Classical.byContradiction fun u => c2028 h u b19 b18 b17 b10 b3 b8 b1
  have b21 : v 66 := Classical.byContradiction fun u => c2030 h u b14 b12 b8 a3
  have b22 : v 41 := Classical.byContradiction fun u => h.c869 b20 u b21
  exact c2029 h b21 b22 b20 a0

private theorem c2032 : ¬v 66 → ¬v 52 → ¬v 50 → v 84 → False := by
  intro a0 a1 a2 a3
  have b0 : ¬v 56 := fun u => h.c1112 a1 u a0
  exact c2030 h a0 b0 a1 a2 a3

private theorem c2033 : v 31 → ¬v 35 → v 30 → ¬v 65 → ¬v 50 → ¬v 36 → ¬v 51 → False := by
  intro a0 a1 a2 a3 a4 a5 a6
  have b0 : v 29 := Classical.byContradiction fun u => h.c676 u a2 a4
  have b1 : ¬v 55 := fun u => h.c1100 a6 u a3
  have b2 : v 176 := Classical.byContradiction fun u => h.c1101 a4 a6 b1 a3 u
  have b3 : ¬v 40 := fun u => h.c860 a5 u a3
  have b4 : v 142 := Classical.byContradiction fun u => h.c695 b0 a0 a5 a6 u
  have b5 : v 146 := Classical.byContradiction fun u => h.c743 a2 a0 b3 b1 u
  exact c2028 h a1 b5 b2 b4 a2 a3 a4 a5

private theorem c2034 : v 56 → v 30 → False := by
  intro a0 a1
  have b0 : v 32 := Classical.byContradiction fun u => h.c747 a1 u a0
  exact c2024 h a0 b0 a1

private theorem c2035 : v 30 → v 44 → v 210 → v 84 → False := by
  intro a0 a1 a2 a3
  have b0 : ¬v 37 := fun u => c2031 h u a1 a2 a3
  have b1 : v 69 := Classical.byContradiction fun u => c1920 h u a2 a3
  have b2 : ¬v 36 := fun u => c1947 h u b1
  have b3 : v 75 := Classical.byContradiction fun u => c1946 h b2 u a2 a3
  have b4 : ¬v 65 := fun u => c2026 h u b3 b1
  have b5 : ¬v 72 := fun u => c1929 h u a3
  have b6 : ¬v 81 := fun u => c1735 h a3 u a2
  have b7 : ¬v 78 := fun u => c2019 h u a3
  have b8 : ¬v 50 := fun u => c1959 h u b7 b3 b1 b6 b5
  have b9 : ¬v 51 := fun u => c1754 h b1 u
  have b10 : v 29 := Classical.byContradiction fun u => h.c676 u a0 b8
  have b11 : ¬v 52 := fun u => c1778 h b10 u
  have b12 : v 66 := Classical.byContradiction fun u => c2032 h u b11 b8 a3
  have b13 : ¬v 35 := fun u => h.c867 u b0 b12
  have b14 : ¬v 31 := fun u => c2033 h u b13 a0 b4 b8 b2 b9
  have b15 : v 56 := Classical.byContradiction fun u => c2025 h b14 u a1 a2 a3
  exact c2034 h b15 a0

private theorem c2036 : v 29 → v 44 → v 210 → v 84 → False := by
  intro a0 a1 a2 a3
  have b0 : ¬v 72 := fun u => c1929 h u a3
  have b1 : ¬v 81 := fun u => c1735 h a3 u a2
  have b2 : v 69 := Classical.byContradiction fun u => c1920 h u a2 a3
  have b3 : ¬v 51 := fun u => c1754 h b2 u
  have b4 : ¬v 36 := fun u => c1947 h u b2
  have b5 : v 75 := Classical.byContradiction fun u => c1946 h b4 u a2 a3
  have b6 : ¬v 78 := fun u => c2019 h u a3
  have b7 : ¬v 50 := fun u => c1959 h u b6 b5 b2 b1 b0
  have b8 : ¬v 65 := fun u => c2026 h u b5 b2
  have b9 : v 76 := Classical.byContradiction fun u => c2027 h b8 u b7
  have b10 : ¬v 83 := fun u => c2021 h b9 u
  have b11 : ¬v 30 := fun u => c2035 h u a1 a2 a3
  have b12 : ¬v 31 := fun u => c1948 h u b11 b5
  have b13 : v 60 := Classical.byContradiction fun u => c1807 h u b12 b10
  have b14 : v 70 := Classical.byContradiction fun u => h.c1158 b3 b13 u
  have b15 : v 202 := Classical.byContradiction fun u => h.c1415 b2 b14 b0 b1 u
  have b16 : v 59 := Classical.byContradiction fun u => h.c786 b12 a1 u
  have b17 : ¬v 37 := fun u => c2031 h u a1 a2 a3
  have b18 : ¬v 47 := fun u => h.c942 b17 u b0
  have b19 : ¬v 38 := fun u => h.c938 b17 u b18
  have b20 : ¬v 62 := fun u => c1855 h u a3
  have b21 : ¬v 52 := fun u => c1778 h a0 u
  have b22 : ¬v 53 := fun u => h.c713 a0 b19 u
  have b23 : v 183 := Classical.byContradiction fun u => h.c1185 b21 b22 b20 b0 u
  have b24 : v 180 := Classical.byContradiction fun u => h.c1150 b3 b21 b16 b2 u
  exact c1924 h b14 b23 b24 b16 b22 b12 b15 b3 b1 b20

private theorem c2037 : v 44 → v 210 → v 84 → False := by
  intro a0 a1 a2
  have b0 : ¬v 72 := fun u => c1929 h u a2
  have b1 : ¬v 81 := fun u => c1735 h a2 u a1
  have b2 : v 69 := Classical.byContradiction fun u => c1920 h u a1 a2
  have b3 : ¬v 36 := fun u => c1947 h u b2
  have b4 : v 75 := Classical.byContradiction fun u => c1946 h b3 u a1 a2
  have b5 : ¬v 78 := fun u => c2019 h u a2
  have b6 : ¬v 50 := fun u => c1959 h u b5 b4 b2 b1 b0
  have b7 : ¬v 51 := fun u => c1754 h b2 u
  have b8 : ¬v 65 := fun u => c2026 h u b4 b2
  have b9 : ¬v 55 := fun u => h.c1100 b7 u b8
  have b10 : v 176 := Classical.byContradiction fun u => h.c1101 b6 b7 b9 b8 u
  have b11 : ¬v 40 := fun u => h.c860 b3 u b8
  have b12 : ¬v 30 := fun u => c2035 h u a0 a1 a2
  have b13 : ¬v 31 := fun u => c1948 h u b12 b4
  have b14 : ¬v 35 := fun u => h.c680 b12 u b6
  have b15 : v 146 := Classical.byContradiction fun u => h.c741 b12 b13 b11 b9 u
  have b16 : v 156 := Classical.byContradiction fun u => h.c861 b14 b3 b11 b8 u
  have b17 : ¬v 29 := fun u => c2036 h u a0 a1 a2
  have b18 : v 142 := Classical.byContradiction fun u => h.c693 b17 b13 b3 b7 u
  have b19 : v 141 := Classical.byContradiction fun u => h.c681 b17 b12 b14 b6 u
  exact h.c1583 b19 b18 b15 b16 b10

private theorem c2038 : ¬v 29 → ¬v 65 → ¬v 50 → ¬v 36 → ¬v 51 → False := by
  intro a0 a1 a2 a3 a4
  have b0 : ¬v 55 := fun u => h.c1100 a4 u a1
  have b1 : v 176 := Classical.byContradiction fun u => h.c1101 a2 a4 b0 a1 u
  have b2 : ¬v 40 := fun u => h.c860 a3 u a1
  have b3 : ¬v 31 := fun u => h.c688 a0 u a4
  have b4 : ¬v 35 := fun u => h.c678 a0 u a2
  have b5 : ¬v 30 := fun u => h.c676 a0 u a2
  have b6 : v 142 := Classical.byContradiction fun u => h.c693 a0 b3 a3 a4 u
  have b7 : v 141 := Classical.byContradiction fun u => h.c681 a0 b5 b4 a2 u
  have b8 : v 156 := Classical.byContradiction fun u => h.c861 b4 a3 b2 a1 u
  have b9 : v 146 := Classical.byContradiction fun u => h.c741 b5 b3 b2 b0 u
  exact h.c1583 b7 b6 b9 b8 b1

private theorem c2039 : ¬v 31 → v 210 → v 84 → False := by
  intro a0 a1 a2
  have b0 : ¬v 81 := fun u => c1735 h a2 u a1
  have b1 : ¬v 44 := fun u => c2037 h u a1 a2
  have b2 : ¬v 47 := fun u => h.c1050 b1 u b0
  have b3 : v 69 := Classical.byContradiction fun u => c1920 h u a1 a2
  have b4 : ¬v 37 := fun u => h.c907 u b1 b3
  have b5 : ¬v 38 := fun u => h.c938 b4 u b2
  have b6 : ¬v 51 := fun u => c1754 h b3 u
  have b7 : ¬v 36 := fun u => c1947 h u b3
  have b8 : ¬v 72 := fun u => c1929 h u a2
  have b9 : v 75 := Classical.byContradiction fun u => c1946 h b7 u a1 a2
  have b10 : ¬v 78 := fun u => c2019 h u a2
  have b11 : ¬v 50 := fun u => c1959 h u b10 b9 b3 b0 b8
  have b12 : ¬v 65 := fun u => c2026 h u b9 b3
  have b13 : v 29 := Classical.byContradiction fun u => c2038 h u b12 b11 b7 b6
  have b14 : ¬v 53 := fun u => h.c713 b13 b5 u
  have b15 : ¬v 62 := fun u => c1855 h u a2
  have b16 : ¬v 52 := fun u => c1778 h b13 u
  have b17 : v 183 := Classical.byContradiction fun u => h.c1185 b16 b14 b15 b8 u
  have b18 : v 76 := Classical.byContradiction fun u => c2027 h b12 u b11
  have b19 : ¬v 83 := fun u => c2021 h b18 u
  have b20 : v 60 := Classical.byContradiction fun u => c1807 h u a0 b19
  have b21 : v 70 := Classical.byContradiction fun u => h.c1158 b6 b20 u
  have b22 : v 59 := Classical.byContradiction fun u => h.c1286 u b20 b15
  have b23 : ¬v 180 := fun u => c1956 h b21 u b17 b14 b22 a0 a1 a2
  exact h.c1150 b6 b16 b22 b3 b23

private theorem c2040 : v 210 → v 84 → False := by
  intro a0 a1
  have b0 : ¬v 78 := fun u => c2019 h u a1
  have b1 : ¬v 72 := fun u => c1929 h u a1
  have b2 : ¬v 81 := fun u => c1735 h a1 u a0
  have b3 : v 69 := Classical.byContradiction fun u => c1920 h u a0 a1
  have b4 : ¬v 51 := fun u => c1754 h b3 u
  have b5 : ¬v 36 := fun u => c1947 h u b3
  have b6 : v 75 := Classical.byContradiction fun u => c1946 h b5 u a0 a1
  have b7 : ¬v 50 := fun u => c1959 h u b0 b6 b3 b2 b1
  have b8 : ¬v 65 := fun u => c2026 h u b6 b3
  have b9 : ¬v 40 := fun u => h.c860 b5 u b8
  have b10 : ¬v 44 := fun u => c2037 h u a0 a1
  have b11 : ¬v 37 := fun u => h.c907 u b10 b3
  have b12 : v 29 := Classical.byContradiction fun u => c2038 h u b8 b7 b5 b4
  have b13 : ¬v 52 := fun u => c1778 h b12 u
  have b14 : v 66 := Classical.byContradiction fun u => c2032 h u b13 b7 a1
  have b15 : ¬v 35 := fun u => h.c867 u b11 b14
  have b16 : v 31 := Classical.byContradiction fun u => c2039 h u a0 a1
  have b17 : v 30 := Classical.byContradiction fun u => h.c734 u b16 b9
  exact c2033 h b16 b15 b17 b8 b7 b5 b4

private theorem c2041 : ¬v 75 → v 30 → ¬v 58 → ¬v 82 → ¬v 81 → ¬v 59 → False := by
  intro a0 a1 a2 a3 a4 a5
  have b0 : ¬v 56 := fun u => c2034 h u a1
  have b1 : ¬v 63 := fun u => h.c1302 a5 u a3
  have b2 : ¬v 61 := fun u => h.c1300 a5 u a3
  have b3 : v 193 := Classical.byContradiction fun u => h.c1305 a5 b2 b1 a3 u
  have b4 : v 40 := Classical.byContradiction fun u => c1922 h u a0 a4
  have b5 : ¬v 77 := fun u => h.c1468 a0 u a3
  have b6 : ¬v 79 := fun u => h.c1470 a0 u a3
  have b7 : ¬v 55 := fun u => c1942 h u a1 b4
  have b8 : v 207 := Classical.byContradiction fun u => h.c1473 a0 b5 b6 a3 u
  have b9 : v 188 := Classical.byContradiction fun u => h.c1245 b7 a2 b2 b5 u
  have b10 : v 190 := Classical.byContradiction fun u => h.c1269 b0 a2 b1 b6 u
  have b11 : v 186 := Classical.byContradiction fun u => h.c1221 b7 b0 a5 a0 u
  exact h.c1629 b11 b9 b10 b3 b8

private theorem c2042 : v 35 → v 66 → False := by
  intro a0 a1
  have b0 : v 37 := Classical.byContradiction fun u => h.c867 a0 u a1
  have b1 : v 41 := Classical.byContradiction fun u => h.c869 a0 u a1
  exact c2029 h a1 b1 a0 b0

private theorem c2043 : v 30 → ¬v 58 → v 69 → ¬v 35 → ¬v 51 → v 31 → False := by
  intro a0 a1 a2 a3 a4 a5
  have b0 : ¬v 36 := fun u => c1947 h u a2
  have b1 : ¬v 82 := fun u => c1936 h u a2
  have b2 : ¬v 81 := fun u => c1868 h u a2
  have b3 : v 29 := Classical.byContradiction fun u => h.c688 u a5 a4
  have b4 : ¬v 50 := fun u => c1788 h b3 u
  have b5 : ¬v 59 := fun u => c1847 h u a5
  have b6 : v 75 := Classical.byContradiction fun u => c2041 h u a0 a1 b1 b2 b5
  have b7 : v 65 := Classical.byContradiction fun u => c2033 h a5 a3 a0 u b4 b0 a4
  exact c2026 h b7 b6 a2

private theorem c2044 : v 69 → ¬v 51 → v 31 → v 84 → False := by
  intro a0 a1 a2 a3
  have b0 : v 29 := Classical.byContradiction fun u => h.c688 u a2 a1
  have b1 : ¬v 50 := fun u => c1788 h b0 u
  have b2 : ¬v 59 := fun u => c1847 h u a2
  have b3 : ¬v 52 := fun u => h.c1142 a1 u b2
  have b4 : v 66 := Classical.byContradiction fun u => c2032 h u b3 b1 a3
  have b5 : ¬v 35 := fun u => c2042 h u b4
  have b6 : ¬v 78 := fun u => c2019 h u a3
  have b7 : ¬v 57 := fun u => c1950 h b3 b4 u b6 a3
  have b8 : ¬v 62 := fun u => c1855 h u a3
  have b9 : ¬v 60 := fun u => h.c1286 b2 u b8
  have b10 : ¬v 210 := fun u => c2040 h u a3
  have b11 : ¬v 81 := fun u => c1868 h u a0
  have b12 : ¬v 82 := fun u => c1936 h u a0
  have b13 : ¬v 83 := fun u => h.c1510 b11 b12 u a3 b10
  have b14 : ¬v 64 := fun u => h.c1314 b9 u b13
  have b15 : ¬v 58 := fun u => h.c1274 b7 u b14
  have b16 : ¬v 30 := fun u => c2043 h u b15 a0 b5 a1 a2
  have b17 : ¬v 75 := fun u => c1948 h a2 b16 u
  have b18 : ¬v 33 := fun u => h.c760 b16 u b7
  have b19 : ¬v 42 := fun u => h.c762 b16 u b7
  have b20 : ¬v 76 := fun u => h.c1454 b17 u b6
  have b21 : v 80 := Classical.byContradiction fun u => c1927 h b7 u b19 b18 b16
  exact h.c1482 b20 b21 b13

private theorem c2046 : ¬v 81 → ¬v 69 → ¬v 51 → False := by
  intro a0 a1 a2
  have b0 : v 202 := Classical.byContradiction fun u => c1696 h a1 a0 u
  exact c1823 h a0 a2 a1 b0

private theorem c2047 : v 81 → v 84 → False := by
  intro a0 a1
  have b0 : ¬v 210 := fun u => c2040 h u a1
  have b1 : v 82 := Classical.byContradiction fun u => h.c1503 a0 u a1
  have b2 : v 83 := Classical.byContradiction fun u => h.c1505 a0 u a1
  exact h.c1512 a0 b1 b2 a1 b0

private theorem c2048 : ¬v 69 → ¬v 59 → v 84 → False := by
  intro a0 a1 a2
  have b0 : ¬v 81 := fun u => c2047 h u a2
  have b1 : ¬v 210 := fun u => c2040 h u a2
  have b2 : ¬v 78 := fun u => c2019 h u a2
  have b3 : ¬v 72 := fun u => c1929 h u a2
  have b4 : ¬v 62 := fun u => c1855 h u a2
  have b5 : ¬v 70 := fun u => h.c1406 a0 u b3
  have b6 : v 51 := Classical.byContradiction fun u => c2046 h b0 a0 u
  have b7 : ¬v 29 := fun u => c1837 h u b6
  have b8 : v 52 := Classical.byContradiction fun u => c1903 h u b7 b3 b4
  have b9 : v 75 := Classical.byContradiction fun u => c1910 h u b2 b8 a0 b0
  have b10 : ¬v 53 := fun u => c1848 h a1 u b0 b8 b6 a0
  have b11 : v 131 := Classical.byContradiction fun u => c2009 h b9 u
  have b12 : v 74 := Classical.byContradiction fun u => c1861 h u b10 b7
  have b13 : v 83 := Classical.byContradiction fun u => h.c1434 b5 b12 u
  have b14 : v 82 := Classical.byContradiction fun u => h.c1510 b0 u b13 a2 b1
  have b15 : v 138 := Classical.byContradiction fun u => c2016 h b14 u
  have b16 : v 79 := Classical.byContradiction fun u => h.c1469 b9 u b14
  have b17 : v 77 := Classical.byContradiction fun u => h.c1467 b9 u b14
  have b18 : v 135 := Classical.byContradiction fun u => c2013 h b16 u
  have b19 : v 207 := Classical.byContradiction fun u => h.c1476 b9 b17 b16 b14 u
  have b20 : v 133 := Classical.byContradiction fun u => c2011 h b17 u
  exact h.c1579 b11 b20 b18 b15 b19

private theorem c2049 : v 31 → v 84 → False := by
  intro a0 a1
  have b0 : ¬v 59 := fun u => c1847 h u a0
  have b1 : v 69 := Classical.byContradiction fun u => c2048 h u b0 a1
  have b2 : ¬v 51 := fun u => c1754 h b1 u
  exact c2044 h b1 b2 a0 a1

private theorem c2050 : ¬v 52 → v 69 → v 84 → False := by
  intro a0 a1 a2
  have b0 : ¬v 72 := fun u => c1929 h u a2
  have b1 : ¬v 81 := fun u => c2047 h u a2
  have b2 : ¬v 51 := fun u => c1754 h a1 u
  have b3 : ¬v 31 := fun u => c2049 h u a2
  have b4 : ¬v 210 := fun u => c2040 h u a2
  have b5 : ¬v 82 := fun u => c1936 h u a1
  have b6 : ¬v 83 := fun u => h.c1510 b1 b5 u a2 b4
  have b7 : v 60 := Classical.byContradiction fun u => c1807 h u b3 b6
  have b8 : v 70 := Classical.byContradiction fun u => h.c1158 b2 b7 u
  have b9 : v 202 := Classical.byContradiction fun u => h.c1415 a1 b8 b0 b1 u
  have b10 : ¬v 62 := fun u => c1855 h u a2
  have b11 : v 59 := Classical.byContradiction fun u => h.c1286 u b7 b10
  have b12 : ¬v 53 := fun u => h.c1178 a0 u b10
  have b13 : v 183 := Classical.byContradiction fun u => h.c1185 a0 b12 b10 b0 u
  have b14 : v 180 := Classical.byContradiction fun u => h.c1150 b2 a0 b11 a1 u
  exact c1924 h b8 b13 b14 b11 b12 b3 b9 b2 b1 b10

private theorem c2051 : v 75 → v 69 → v 84 → False := by
  intro a0 a1 a2
  have b0 : v 52 := Classical.byContradiction fun u => c2050 h u a1 a2
  have b1 : ¬v 29 := fun u => c1778 h u b0
  have b2 : ¬v 36 := fun u => c1947 h u a1
  have b3 : ¬v 51 := fun u => c1754 h a1 u
  have b4 : ¬v 81 := fun u => c2047 h u a2
  have b5 : ¬v 78 := fun u => c2019 h u a2
  have b6 : ¬v 72 := fun u => c1929 h u a2
  have b7 : ¬v 65 := fun u => c2026 h u a0 a1
  have b8 : ¬v 50 := fun u => c1959 h u b5 a0 a1 b4 b6
  exact c2038 h b1 b7 b8 b2 b3

private theorem c2052 : v 69 → v 84 → False := by
  intro a0 a1
  have b0 : ¬v 31 := fun u => c2049 h u a1
  have b1 : ¬v 81 := fun u => c2047 h u a1
  have b2 : ¬v 51 := fun u => c1754 h a0 u
  have b3 : ¬v 36 := fun u => c1947 h u a0
  have b4 : v 52 := Classical.byContradiction fun u => c2050 h u a0 a1
  have b5 : ¬v 29 := fun u => c1778 h u b4
  have b6 : ¬v 75 := fun u => c2051 h u a0 a1
  have b7 : v 66 := Classical.byContradiction fun u => h.c1340 u a0 b6
  have b8 : v 65 := Classical.byContradiction fun u => h.c1338 u a0 b6
  have b9 : v 40 := Classical.byContradiction fun u => c1922 h u b6 b1
  have b10 : ¬v 50 := fun u => c1713 h u b7
  have b11 : ¬v 30 := fun u => h.c733 u b0 b9
  exact c1939 h b5 b0 b11 b3 b9 b10 b8 b2

private theorem c2053 : v 84 → False := by
  intro a0
  have b0 : ¬v 62 := fun u => c1855 h u a0
  have b1 : ¬v 78 := fun u => c2019 h u a0
  have b2 : ¬v 210 := fun u => c2040 h u a0
  have b3 : ¬v 81 := fun u => c2047 h u a0
  have b4 : ¬v 31 := fun u => c2049 h u a0
  have b5 : ¬v 69 := fun u => c2052 h u a0
  have b6 : v 51 := Classical.byContradiction fun u => c2046 h b3 b5 u
  have b7 : v 36 := Classical.byContradiction fun u => c1917 h u b5 b3
  have b8 : v 59 := Classical.byContradiction fun u => c2048 h b5 u a0
  have b9 : v 52 := Classical.byContradiction fun u => h.c1148 u b8 b5
  have b10 : v 75 := Classical.byContradiction fun u => c1910 h u b1 b9 b5 b3
  have b11 : v 131 := Classical.byContradiction fun u => c2009 h b10 u
  have b12 : ¬v 66 := fun u => h.c1339 u b5 b10
  have b13 : ¬v 65 := fun u => h.c1337 u b5 b10
  have b14 : v 50 := Classical.byContradiction fun u => h.c1108 u b9 b12
  have b15 : ¬v 56 := fun u => c1918 h u b14 b13 b10 b7 b6
  have b16 : ¬v 53 := fun u => c1853 h b15 b0 u b12 b1 b9
  have b17 : ¬v 60 := fun u => h.c1153 b6 b16 u
  have b18 : v 83 := Classical.byContradiction fun u => c1807 h b17 b4 u
  have b19 : v 82 := Classical.byContradiction fun u => h.c1510 b3 u b18 a0 b2
  have b20 : v 138 := Classical.byContradiction fun u => c2016 h b19 u
  have b21 : v 79 := Classical.byContradiction fun u => h.c1469 b10 u b19
  have b22 : v 77 := Classical.byContradiction fun u => h.c1467 b10 u b19
  have b23 : v 135 := Classical.byContradiction fun u => c2013 h b21 u
  have b24 : v 207 := Classical.byContradiction fun u => h.c1476 b10 b22 b21 b19 u
  have b25 : v 133 := Classical.byContradiction fun u => c2011 h b22 u
  exact h.c1579 b11 b25 b23 b20 b24

private theorem c2054 : ¬v 81 → v 51 → ¬v 69 → False := by
  intro a0 a1 a2
  have b0 : ¬v 84 := fun u => c2053 h u
  have b1 : ¬v 71 := fun u => c1836 h u a1
  have b2 : ¬v 70 := fun u => c1727 h a1 u
  have b3 : ¬v 82 := fun u => h.c1504 a0 u b0
  have b4 : ¬v 83 := fun u => h.c1506 a0 u b0
  have b5 : ¬v 72 := fun u => h.c1410 a2 u a0
  have b6 : v 202 := Classical.byContradiction fun u => c1696 h a2 a0 u
  have b7 : ¬v 73 := fun u => h.c1422 a2 u b3
  have b8 : v 203 := Classical.byContradiction fun u => h.c1425 a2 b1 b7 b3 u
  have b9 : v 210 := Classical.byContradiction fun u => h.c1509 a0 b3 b4 b0 u
  have b10 : ¬v 74 := fun u => h.c1434 b2 u b4
  have b11 : v 205 := Classical.byContradiction fun u => c1893 h b5 b0 u
  have b12 : ¬v 204 := fun u => h.c1637 b6 b8 u b11 b9
  exact h.c1437 b2 b1 b10 b4 b12

private theorem c2055 : v 75 → ¬v 72 → v 51 → ¬v 69 → False := by
  intro a0 a1 a2 a3
  have b0 : ¬v 84 := fun u => c2053 h u
  have b1 : ¬v 29 := fun u => c1837 h u a2
  have b2 : ¬v 73 := fun u => h.c1444 a1 u b0
  have b3 : v 52 := Classical.byContradiction fun u => c1835 h b2 b1 u
  have b4 : v 81 := Classical.byContradiction fun u => c2054 h u a2 a3
  have b5 : v 137 := Classical.byContradiction fun u => c2015 h b4 u
  have b6 : ¬v 70 := fun u => c1727 h a2 u
  have b7 : v 131 := Classical.byContradiction fun u => c2009 h a0 u
  have b8 : v 78 := Classical.byContradiction fun u => h.c1457 a0 u b4
  have b9 : v 76 := Classical.byContradiction fun u => h.c1455 a0 u b4
  have b10 : v 134 := Classical.byContradiction fun u => c2012 h b8 u
  have b11 : v 206 := Classical.byContradiction fun u => c1802 h b8 b3 u b4 a3 b6 a1
  have b12 : v 132 := Classical.byContradiction fun u => c2010 h b9 u
  exact h.c1578 b7 b12 b10 b5 b11

private theorem c2058 : ¬v 50 → ¬v 78 → ¬v 72 → ¬v 29 → False := by
  intro a0 a1 a2 a3
  have b0 : ¬v 84 := fun u => c2053 h u
  have b1 : ¬v 79 := fun u => h.c1492 a1 u b0
  have b2 : ¬v 80 := fun u => h.c1494 a1 u b0
  have b3 : v 209 := Classical.byContradiction fun u => h.c1497 a1 b1 b2 b0 u
  have b4 : ¬v 73 := fun u => h.c1444 a2 u b0
  have b5 : v 52 := Classical.byContradiction fun u => c1835 h b4 a3 u
  have b6 : v 205 := Classical.byContradiction fun u => c1893 h a2 b0 u
  have b7 : ¬v 74 := fun u => h.c1446 a2 u b0
  have b8 : v 66 := Classical.byContradiction fun u => h.c1108 a0 b5 u
  have b9 : v 68 := Classical.byContradiction fun u => c1776 h a3 u a0
  have b10 : v 67 := Classical.byContradiction fun u => c1909 h u a0 a3
  have b11 : v 200 := Classical.byContradiction fun u => h.c1391 b8 b9 b4 b1 u
  have b12 : v 201 := Classical.byContradiction fun u => h.c1403 b10 b9 b7 b2 u
  have b13 : v 199 := Classical.byContradiction fun u => c1688 h b10 a2 a1 u
  exact h.c1636 b13 b11 b12 b6 b3

private theorem c2059 : ¬v 78 → ¬v 72 → ¬v 29 → False := by
  intro a0 a1 a2
  have b0 : ¬v 84 := fun u => c2053 h u
  have b1 : v 205 := Classical.byContradiction fun u => c1893 h a1 b0 u
  have b2 : ¬v 74 := fun u => h.c1446 a1 u b0
  have b3 : ¬v 73 := fun u => h.c1444 a1 u b0
  have b4 : ¬v 79 := fun u => h.c1492 a0 u b0
  have b5 : ¬v 80 := fun u => h.c1494 a0 u b0
  have b6 : v 209 := Classical.byContradiction fun u => h.c1497 a0 b4 b5 b0 u
  have b7 : v 50 := Classical.byContradiction fun u => c2058 h u a0 a1 a2
  have b8 : ¬v 66 := fun u => c1713 h b7 u
  have b9 : v 200 := Classical.byContradiction fun u => c1757 h b8 b4 b3 u
  exact c1864 h b8 b5 b9 a0 b2 a1 b3 b1 b6

private theorem c2064 : v 56 → v 57 → v 62 → v 78 → False := by
  intro a0 a1 a2 a3
  have b0 : v 113 := Classical.byContradiction fun u => c1991 h a1 u
  have b1 : v 118 := Classical.byContradiction fun u => c1996 h a2 u
  have b2 : v 134 := Classical.byContradiction fun u => c2012 h a3 u
  have b3 : v 112 := Classical.byContradiction fun u => c1990 h a0 u
  have b4 : v 189 := Classical.byContradiction fun u => h.c1260 a0 a1 a2 a3 u
  exact h.c1561 b3 b0 b1 b2 b4

private theorem c2067 : ¬v 37 → ¬v 47 → ¬v 48 → ¬v 49 → ¬v 72 → False := by
  intro a0 a1 a2 a3 a4
  have b0 : ¬v 84 := fun u => c2053 h u
  have b1 : v 175 := Classical.byContradiction fun u => h.c1089 a1 a2 a3 b0 u
  have b2 : v 205 := Classical.byContradiction fun u => c1893 h a4 b0 u
  have b3 : ¬v 74 := fun u => h.c1446 a4 u b0
  have b4 : ¬v 73 := fun u => h.c1444 a4 u b0
  have b5 : ¬v 38 := fun u => h.c938 a0 u a1
  have b6 : v 163 := Classical.byContradiction fun u => h.c945 a0 b5 a1 a4 u
  have b7 : ¬v 39 := fun u => h.c952 a0 u b4
  have b8 : v 164 := Classical.byContradiction fun u => h.c957 a0 b7 a2 b4 u
  have b9 : v 165 := Classical.byContradiction fun u => h.c969 b5 b7 a3 b3 u
  exact h.c1612 b6 b8 b9 b1 b2

private theorem c2068 : v 37 → v 141 → v 35 → v 147 → ¬v 32 → ¬v 41 → v 177 → ¬v 72 → ¬v 29 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  have b0 : ¬v 84 := fun u => c2053 h u
  have b1 : v 78 := Classical.byContradiction fun u => c2059 h u a7 a8
  have b2 : ¬v 66 := fun u => h.c1373 u a7 b1
  have b3 : ¬v 73 := fun u => h.c1444 a7 u b0
  have b4 : v 52 := Classical.byContradiction fun u => c1835 h b3 a8 u
  have b5 : v 143 := Classical.byContradiction fun u => h.c706 a8 a4 a0 b4 u
  have b6 : v 157 := Classical.byContradiction fun u => h.c875 a2 a0 a5 b2 u
  exact h.c1584 a1 b5 a3 b6 a6

private theorem c2069 : ¬v 37 → ¬v 49 → ¬v 72 → False := by
  intro a0 a1 a2
  have b0 : ¬v 84 := fun u => c2053 h u
  have b1 : ¬v 73 := fun u => h.c1444 a2 u b0
  have b2 : ¬v 47 := fun u => h.c942 a0 u a2
  have b3 : v 48 := Classical.byContradiction fun u => c2067 h a0 b2 u a1 a2
  exact h.c954 a0 b3 b1

private theorem c2070 : v 37 → v 147 → ¬v 32 → ¬v 41 → v 177 → ¬v 30 → ¬v 72 → ¬v 29 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  have b0 : ¬v 84 := fun u => c2053 h u
  have b1 : ¬v 73 := fun u => h.c1444 a6 u b0
  have b2 : v 52 := Classical.byContradiction fun u => c1835 h b1 a7 u
  have b3 : v 78 := Classical.byContradiction fun u => c2059 h u a6 a7
  have b4 : ¬v 66 := fun u => h.c1373 u a6 b3
  have b5 : v 50 := Classical.byContradiction fun u => h.c1108 u b2 b4
  have b6 : v 35 := Classical.byContradiction fun u => h.c866 u a0 a3
  have b7 : ¬v 141 := fun u => c2068 h a0 u b6 a1 a2 a3 a4 a6 a7
  exact h.c682 a7 a5 b6 b5 b7

private theorem c2071 : ¬v 37 → ¬v 72 → False := by
  intro a0 a1
  have b0 : ¬v 84 := fun u => c2053 h u
  have b1 : ¬v 47 := fun u => h.c942 a0 u a1
  have b2 : v 49 := Classical.byContradiction fun u => c2069 h a0 u a1
  exact h.c1086 b1 b2 b0

private theorem c2073 : v 30 → v 55 → False := by
  intro a0 a1
  have b0 : ¬v 40 := fun u => c1942 h a1 a0 u
  exact h.c737 a0 b0 a1

private theorem c2075 : v 56 → v 78 → False := by
  intro a0 a1
  have b0 : v 62 := Classical.byContradiction fun u => h.c1253 a0 u a1
  have b1 : v 57 := Classical.byContradiction fun u => h.c1251 a0 u a1
  exact c2064 h a0 b1 b0 a1

private theorem c2076 : ¬v 72 → v 51 → ¬v 69 → False := by
  intro a0 a1 a2
  have b0 : ¬v 84 := fun u => c2053 h u
  have b1 : ¬v 29 := fun u => c1837 h u a1
  have b2 : ¬v 73 := fun u => h.c1444 a0 u b0
  have b3 : v 52 := Classical.byContradiction fun u => c1835 h b2 b1 u
  have b4 : ¬v 75 := fun u => c2055 h u a0 a1 a2
  have b5 : v 78 := Classical.byContradiction fun u => c2059 h u a0 b1
  have b6 : ¬v 66 := fun u => h.c1373 u a0 b5
  have b7 : v 50 := Classical.byContradiction fun u => h.c1108 u b3 b6
  have b8 : ¬v 65 := fun u => c1908 h b7 u a1
  have b9 : v 196 := Classical.byContradiction fun u => h.c1341 b8 b6 a2 b4 u
  have b10 : v 55 := Classical.byContradiction fun u => c1741 h u b3 b8 b4 a2 b6 b9
  have b11 : v 37 := Classical.byContradiction fun u => c2071 h u a0
  have b12 : ¬v 30 := fun u => c2073 h u b10
  have b13 : ¬v 56 := fun u => c2075 h u b5
  have b14 : v 177 := Classical.byContradiction fun u => h.c1115 b7 b3 b13 b6 u
  have b15 : ¬v 41 := fun u => h.c750 b12 u b13
  have b16 : ¬v 32 := fun u => h.c748 b12 u b13
  have b17 : v 147 := Classical.byContradiction fun u => h.c753 b12 b16 b15 b13 u
  exact c2070 h b11 b17 b16 b15 b14 b12 a0 b1

private theorem c2078 : ¬v 80 → ¬v 68 → ¬v 67 → v 78 → v 73 → v 72 → False := by
  intro a0 a1 a2 a3 a4 a5
  have b0 : ¬v 84 := fun u => c2053 h u
  have b1 : v 128 := Classical.byContradiction fun u => c2006 h a5 u
  have b2 : ¬v 66 := fun u => c1794 h u a3 b1
  have b3 : v 79 := Classical.byContradiction fun u => h.c1386 b2 a4 u
  have b4 : v 200 := Classical.byContradiction fun u => h.c1390 b2 a1 a4 b3 u
  have b5 : v 199 := Classical.byContradiction fun u => c1682 h a2 a5 a3 u
  have b6 : ¬v 74 := fun u => h.c1398 a2 u a0
  have b7 : v 201 := Classical.byContradiction fun u => h.c1401 a2 a1 b6 a0 u
  have b8 : v 209 := Classical.byContradiction fun u => h.c1499 a3 b3 a0 b0 u
  have b9 : v 205 := Classical.byContradiction fun u => h.c1451 a5 a4 b6 b0 u
  exact h.c1636 b5 b4 b7 b9 b8

private theorem c2079 : ¬v 76 → v 196 → ¬v 75 → v 199 → ¬v 65 → v 78 → v 202 → v 81 → ¬v 70 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  have b0 : ¬v 67 := fun u => h.c1346 a4 u a8
  have b1 : v 206 := Classical.byContradiction fun u => h.c1462 a2 a0 a5 a7 u
  have b2 : v 197 := Classical.byContradiction fun u => h.c1353 a4 b0 a8 a0 u
  exact h.c1633 a1 b2 a3 a6 b1

private theorem c2081 : ¬v 83 → v 203 → v 82 → v 73 → v 202 → v 72 → v 81 → ¬v 71 → ¬v 70 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  have b0 : ¬v 84 := fun u => c2053 h u
  have b1 : ¬v 74 := fun u => h.c1434 a8 u a0
  have b2 : v 204 := Classical.byContradiction fun u => h.c1437 a8 a7 b1 a0 u
  have b3 : v 210 := Classical.byContradiction fun u => h.c1511 a6 a2 a0 b0 u
  have b4 : v 205 := Classical.byContradiction fun u => h.c1451 a5 a3 b1 b0 u
  exact h.c1637 a4 a1 b2 b4 b3

private theorem c2082 : ¬v 65 → v 78 → v 51 → ¬v 69 → False := by
  intro a0 a1 a2 a3
  have b0 : v 72 := Classical.byContradiction fun u => c2076 h u a2 a3
  have b1 : v 128 := Classical.byContradiction fun u => c2006 h b0 u
  have b2 : ¬v 66 := fun u => c1794 h u a1 b1
  have b3 : v 81 := Classical.byContradiction fun u => c2054 h u a2 a3
  have b4 : ¬v 70 := fun u => c1727 h a2 u
  have b5 : ¬v 71 := fun u => c1836 h u a2
  have b6 : v 202 := Classical.byContradiction fun u => h.c1414 a3 b4 b0 b3 u
  have b7 : ¬v 29 := fun u => c1837 h u a2
  have b8 : ¬v 52 := fun u => c1810 h u b0
  have b9 : v 73 := Classical.byContradiction fun u => c1835 h u b7 b8
  have b10 : v 82 := Classical.byContradiction fun u => h.c1422 a3 b9 u
  have b11 : v 203 := Classical.byContradiction fun u => c1833 h b9 b5 a3 u
  have b12 : v 83 := Classical.byContradiction fun u => c2081 h u b11 b10 b9 b6 b0 b3 b5 b4
  have b13 : ¬v 76 := fun u => c2021 h u b12
  have b14 : ¬v 75 := fun u => h.c1455 u b13 b3
  have b15 : ¬v 67 := fun u => h.c1346 a0 u b4
  have b16 : v 199 := Classical.byContradiction fun u => c1682 h b15 b0 a1 u
  have b17 : ¬v 196 := fun u => c2079 h b13 u b14 b16 a0 a1 b6 b3 b4
  exact h.c1341 a0 b2 a3 b14 b17

private theorem c2083 : v 78 → v 51 → ¬v 69 → False := by
  intro a0 a1 a2
  have b0 : ¬v 29 := fun u => c1837 h u a1
  have b1 : v 72 := Classical.byContradiction fun u => c2076 h u a1 a2
  have b2 : ¬v 52 := fun u => c1810 h u b1
  have b3 : ¬v 37 := fun u => h.c702 b0 u b2
  have b4 : ¬v 32 := fun u => h.c700 b0 u b2
  have b5 : v 143 := Classical.byContradiction fun u => h.c705 b0 b4 b3 b2 u
  have b6 : v 128 := Classical.byContradiction fun u => c2006 h b1 u
  have b7 : ¬v 66 := fun u => c1794 h u a0 b6
  have b8 : ¬v 56 := fun u => c2075 h u a0
  have b9 : ¬v 41 := fun u => h.c872 b3 u b7
  have b10 : v 65 := Classical.byContradiction fun u => c2082 h u a0 a1 a2
  have b11 : v 55 := Classical.byContradiction fun u => h.c1099 a1 u b10
  have b12 : ¬v 50 := fun u => c1908 h u b10 a1
  have b13 : ¬v 30 := fun u => c2073 h u b11
  have b14 : ¬v 35 := fun u => h.c678 b0 u b12
  have b15 : v 177 := Classical.byContradiction fun u => h.c1113 b12 b2 b8 b7 u
  have b16 : v 147 := Classical.byContradiction fun u => h.c753 b13 b4 b9 b8 u
  have b17 : v 141 := Classical.byContradiction fun u => h.c681 b0 b13 b14 b12 u
  have b18 : v 157 := Classical.byContradiction fun u => h.c873 b14 b3 b9 b7 u
  exact h.c1584 b17 b5 b16 b18 b15

private theorem c2084 : v 51 → ¬v 69 → False := by
  intro a0 a1
  have b0 : ¬v 84 := fun u => c2053 h u
  have b1 : ¬v 70 := fun u => c1727 h a0 u
  have b2 : ¬v 71 := fun u => c1836 h u a0
  have b3 : ¬v 29 := fun u => c1837 h u a0
  have b4 : v 81 := Classical.byContradiction fun u => c2054 h u a0 a1
  have b5 : ¬v 59 := fun u => c1755 h u b4
  have b6 : v 72 := Classical.byContradiction fun u => c2076 h u a0 a1
  have b7 : ¬v 52 := fun u => c1810 h u b6
  have b8 : v 202 := Classical.byContradiction fun u => h.c1414 a1 b1 b6 b4 u
  have b9 : v 73 := Classical.byContradiction fun u => c1835 h u b3 b7
  have b10 : v 82 := Classical.byContradiction fun u => h.c1422 a1 b9 u
  have b11 : v 203 := Classical.byContradiction fun u => c1833 h b9 b2 a1 u
  have b12 : v 83 := Classical.byContradiction fun u => c2081 h u b11 b10 b9 b8 b6 b4 b2 b1
  have b13 : ¬v 76 := fun u => c2021 h u b12
  have b14 : ¬v 75 := fun u => h.c1455 u b13 b4
  have b15 : ¬v 78 := fun u => c2083 h u a0 a1
  have b16 : ¬v 79 := fun u => h.c1492 b15 u b0
  have b17 : ¬v 80 := fun u => h.c1494 b15 u b0
  have b18 : v 209 := Classical.byContradiction fun u => h.c1497 b15 b16 b17 b0 u
  have b19 : v 66 := Classical.byContradiction fun u => h.c1374 u b6 b15
  have b20 : v 56 := Classical.byContradiction fun u => c1890 h u b15 b0 b17 b18
  have b21 : ¬v 41 := fun u => c1891 h b19 b14 b5 a1 b20 u b7
  have b22 : ¬v 47 := fun u => h.c1014 b21 u b15
  have b23 : ¬v 42 := fun u => h.c1012 b21 u b15
  have b24 : ¬v 43 := fun u => h.c1024 b21 u b16
  have b25 : ¬v 48 := fun u => h.c1026 b21 u b16
  have b26 : ¬v 49 := fun u => h.c1086 b22 u b0
  have b27 : v 175 := Classical.byContradiction fun u => h.c1089 b22 b25 b26 b0 u
  have b28 : v 170 := Classical.byContradiction fun u => h.c1029 b21 b24 b25 b16 u
  exact c1879 h b23 b27 b22 b28 b24 b26 b21 b17 b15 b18

private theorem c2085 : ¬v 78 → ¬v 69 → False := by
  intro a0 a1
  have b0 : ¬v 84 := fun u => c2053 h u
  have b1 : ¬v 51 := fun u => c2084 h u a1
  have b2 : ¬v 59 := fun u => h.c1146 b1 u a1
  have b3 : ¬v 52 := fun u => h.c1144 b1 u a1
  have b4 : v 180 := Classical.byContradiction fun u => h.c1149 b1 b3 b2 a1 u
  have b5 : v 81 := Classical.byContradiction fun u => c2046 h u a1 b1
  have b6 : ¬v 79 := fun u => h.c1492 a0 u b0
  have b7 : ¬v 80 := fun u => h.c1494 a0 u b0
  have b8 : ¬v 75 := fun u => h.c1457 u a0 b5
  have b9 : v 209 := Classical.byContradiction fun u => h.c1497 a0 b6 b7 b0 u
  have b10 : v 56 := Classical.byContradiction fun u => c1890 h u a0 b0 b7 b9
  have b11 : v 55 := Classical.byContradiction fun u => h.c1214 u b10 b2
  have b12 : v 66 := Classical.byContradiction fun u => h.c1112 b3 b10 u
  have b13 : ¬v 50 := fun u => h.c1105 u b3 b10
  have b14 : v 65 := Classical.byContradiction fun u => h.c1100 b1 b11 u
  have b15 : v 196 := Classical.byContradiction fun u => h.c1343 b14 b12 a1 b8 u
  exact c1825 h b10 b15 b12 b8 b14 b13 b4 b2 b3 b1

private theorem c2086 : v 66 → v 78 → False := by
  intro a0 a1
  have b0 : v 72 := Classical.byContradiction fun u => h.c1373 a0 u a1
  have b1 : ¬v 128 := fun u => c1794 h a0 a1 u
  exact c2006 h b0 b1

private theorem c2087 : ¬v 79 → ¬v 69 → False := by
  intro a0 a1
  have b0 : v 78 := Classical.byContradiction fun u => c2085 h u a1
  have b1 : ¬v 66 := fun u => c2086 h u b0
  have b2 : ¬v 56 := fun u => c2075 h u b0
  have b3 : ¬v 51 := fun u => c2084 h u a1
  have b4 : ¬v 52 := fun u => h.c1144 b3 u a1
  have b5 : ¬v 58 := fun u => h.c1264 b2 u a0
  have b6 : ¬v 63 := fun u => h.c1266 b2 u a0
  have b7 : ¬v 73 := fun u => h.c1386 b1 u a0
  have b8 : v 200 := Classical.byContradiction fun u => c1757 h b1 a0 b7 u
  have b9 : ¬v 68 := fun u => h.c1384 b1 u a0
  have b10 : v 190 := Classical.byContradiction fun u => h.c1269 b2 b5 b6 a0 u
  have b11 : ¬v 54 := fun u => h.c1190 b4 u b6
  have b12 : v 29 := Classical.byContradiction fun u => c1835 h b7 u b4
  have b13 : v 184 := Classical.byContradiction fun u => h.c1197 b4 b11 b6 b7 u
  have b14 : ¬v 50 := fun u => c1788 h b12 u
  have b15 : v 177 := Classical.byContradiction fun u => h.c1113 b14 b4 b2 b1 u
  have b16 : v 179 := Classical.byContradiction fun u => h.c1137 b14 b11 b5 b9 u
  exact h.c1622 b15 b16 b13 b10 b8

private theorem c2089 : v 35 → v 65 → False := by
  intro a0 a1
  have b0 : v 121 := Classical.byContradiction fun u => c1999 h a1 u
  have b1 : v 91 := Classical.byContradiction fun u => c1969 h a0 u
  have b2 : v 36 := Classical.byContradiction fun u => h.c855 a0 u a1
  have b3 : v 40 := Classical.byContradiction fun u => h.c857 a0 u a1
  have b4 : v 92 := Classical.byContradiction fun u => c1970 h b2 u
  have b5 : v 96 := Classical.byContradiction fun u => c1974 h b3 u
  have b6 : v 156 := Classical.byContradiction fun u => h.c864 a0 b2 b3 a1 u
  exact h.c1528 b1 b4 b5 b0 b6

private theorem c2091 : v 62 → v 202 → v 181 → ¬v 60 → ¬v 53 → v 72 → ¬v 69 → False := by
  intro a0 a1 a2 a3 a4 a5 a6
  have b0 : ¬v 51 := fun u => c2084 h u a6
  have b1 : ¬v 59 := fun u => h.c1146 b0 u a6
  have b2 : ¬v 52 := fun u => h.c1144 b0 u a6
  have b3 : v 180 := Classical.byContradiction fun u => h.c1149 b0 b2 b1 a6 u
  have b4 : v 81 := Classical.byContradiction fun u => c2046 h u a6 b0
  have b5 : v 183 := Classical.byContradiction fun u => h.c1186 b2 a4 a0 a5 u
  have b6 : v 192 := Classical.byContradiction fun u => h.c1294 b1 a3 a0 b4 u
  exact h.c1624 b3 a2 b5 b6 a1

private theorem c2092 : ¬v 32 → ¬v 47 → ¬v 62 → ¬v 49 → ¬v 48 → ¬v 63 → False := by
  intro a0 a1 a2 a3 a4 a5
  have b0 : ¬v 84 := fun u => c2053 h u
  have b1 : v 175 := Classical.byContradiction fun u => h.c1089 a1 a4 a3 b0 u
  have b2 : ¬v 64 := fun u => h.c1328 a5 u b0
  have b3 : v 195 := Classical.byContradiction fun u => h.c1329 a2 a5 b2 b0 u
  have b4 : ¬v 34 := fun u => h.c832 a0 u a5
  have b5 : v 154 := Classical.byContradiction fun u => h.c837 a0 b4 a4 a5 u
  have b6 : ¬v 33 := fun u => h.c818 a0 u a1
  have b7 : v 155 := Classical.byContradiction fun u => h.c849 b6 b4 a3 b2 u
  have b8 : v 153 := Classical.byContradiction fun u => h.c825 a0 b6 a1 a2 u
  exact h.c1602 b8 b5 b7 b1 b3

private theorem c2093 : v 32 → v 141 → v 30 → v 157 → ¬v 41 → ¬v 37 → v 29 → v 177 → ¬v 69 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8
  have b0 : v 78 := Classical.byContradiction fun u => c2085 h u a8
  have b1 : ¬v 56 := fun u => c2075 h u b0
  have b2 : ¬v 51 := fun u => c2084 h u a8
  have b3 : ¬v 52 := fun u => h.c1144 b2 u a8
  have b4 : v 143 := Classical.byContradiction fun u => h.c707 a6 a0 a5 b3 u
  have b5 : v 147 := Classical.byContradiction fun u => h.c755 a2 a0 a4 b1 u
  exact h.c1584 a1 b4 b5 a3 a7

private theorem c2094 : ¬v 62 → ¬v 32 → ¬v 49 → ¬v 48 → ¬v 63 → False := by
  intro a0 a1 a2 a3 a4
  have b0 : ¬v 47 := fun u => h.c822 a1 u a0
  exact c2092 h a1 b0 a0 a2 a3 a4

private theorem c2100 : ¬v 41 → v 141 → v 32 → v 30 → ¬v 35 → v 29 → v 177 → ¬v 69 → False := by
  intro a0 a1 a2 a3 a4 a5 a6 a7
  have b0 : v 78 := Classical.byContradiction fun u => c2085 h u a7
  have b1 : ¬v 66 := fun u => c2086 h u b0
  have b2 : ¬v 37 := fun u => h.c868 a4 u b1
  have b3 : v 157 := Classical.byContradiction fun u => h.c873 a4 b2 a0 b1 u
  exact c2093 h a2 a1 a3 b3 a0 b2 a5 a6 a7

private theorem c2102 : v 32 → ¬v 35 → v 29 → ¬v 50 → ¬v 69 → False := by
  intro a0 a1 a2 a3 a4
  have b0 : v 78 := Classical.byContradiction fun u => c2085 h u a4
  have b1 : ¬v 66 := fun u => c2086 h u b0
  have b2 : ¬v 41 := fun u => h.c870 a1 u b1
  have b3 : ¬v 51 := fun u => c2084 h u a4
  have b4 : ¬v 52 := fun u => h.c1144 b3 u a4
  have b5 : ¬v 56 := fun u => c2075 h u b0
  have b6 : v 177 := Classical.byContradiction fun u => h.c1113 a3 b4 b5 b1 u
  have b7 : v 30 := Classical.byContradiction fun u => h.c746 u a0 b2
  have b8 : ¬v 141 := fun u => c2100 h b2 u a0 b7 a1 a2 b6 a4
  exact h.c683 a2 b7 a1 a3 b8

private theorem c2104 : ¬v 83 → ¬v 76 → v 207 → ¬v 77 → ¬v 80 → v 82 → ¬v 69 → False := by
  intro a0 a1 a2 a3 a4 a5 a6
  have b0 : ¬v 84 := fun u => c2053 h u
  have b1 : v 78 := Classical.byContradiction fun u => c2085 h u a6
  have b2 : v 79 := Classical.byContradiction fun u => c2087 h u a6
  have b3 : v 209 := Classical.byContradiction fun u => h.c1499 b1 b2 a4 b0 u
  have b4 : ¬v 51 := fun u => c2084 h u a6
  have b5 : v 81 := Classical.byContradiction fun u => c2046 h u a6 b4
  have b6 : v 210 := Classical.byContradiction fun u => h.c1511 b5 a5 a0 b0 u
  have b7 : v 208 := Classical.byContradiction fun u => h.c1485 a1 a3 a4 a0 u
  exact c1898 h b1 b0 a4 a2 b7 b3 b6

private theorem c2107 : ¬v 65 → ¬v 50 → ¬v 75 → ¬v 69 → False := by
  intro a0 a1 a2 a3
  have b0 : v 78 := Classical.byContradiction fun u => c2085 h u a3
  have b1 : ¬v 66 := fun u => c2086 h u b0
  have b2 : ¬v 56 := fun u => c2075 h u b0
  have b3 : ¬v 51 := fun u => c2084 h u a3
  have b4 : ¬v 59 := fun u => h.c1146 b3 u a3
  have b5 : ¬v 52 := fun u => h.c1144 b3 u a3
  have b6 : v 180 := Classical.byContradiction fun u => h.c1149 b3 b5 b4 a3 u
  have b7 : ¬v 55 := fun u => h.c1100 b3 u a0
  have b8 : v 196 := Classical.byContradiction fun u => h.c1341 a0 b1 a3 a2 u
  have b9 : v 186 := Classical.byContradiction fun u => h.c1221 b7 b2 b4 a2 u
  exact c1744 h a1 b9 a0 b6 b5 b3 b1 b8

private theorem c2108 : v 76 → v 65 → False := by
  intro a0 a1
  have b0 : v 67 := Classical.byContradiction fun u => h.c1347 a1 u a0
  have b1 : v 70 := Classical.byContradiction fun u => h.c1349 a1 u a0
  exact c1743 h a1 a0 b0 b1

private theorem c2109 : v 70 → v 83 → False := by
  intro a0 a1
  have b0 : v 139 := Classical.byContradiction fun u => c2017 h a1 u
  have b1 : v 126 := Classical.byContradiction fun u => c2004 h a0 u
  have b2 : v 71 := Classical.byContradiction fun u => h.c1431 a0 u a1
  have b3 : v 74 := Classical.byContradiction fun u => h.c1433 a0 u a1
  have b4 : v 127 := Classical.byContradiction fun u => c2005 h b2 u
  have b5 : v 130 := Classical.byContradiction fun u => c2008 h b3 u
  have b6 : v 204 := Classical.byContradiction fun u => h.c1440 a0 b2 b3 a1 u
  exact h.c1576 b1 b4 b5 b0 b6

private theorem c2110 : ¬v 32 → ¬v 62 → False := by
  intro a0 a1
  have b0 : ¬v 84 := fun u => c2053 h u
  have b1 : ¬v 64 := fun u => h.c1326 a1 u b0
  have b2 : ¬v 63 := fun u => h.c1324 a1 u b0
  have b3 : ¬v 33 := fun u => h.c820 a0 u a1
  have b4 : ¬v 48 := fun u => h.c834 a0 u b2
  have b5 : ¬v 49 := fun u => h.c846 b3 u b1
  exact c2094 h a1 a0 b5 b4 b2

private theorem c2111 : ¬v 50 → ¬v 80 → ¬v 75 → v 72 → ¬v 69 → False := by
  intro a0 a1 a2 a3 a4
  have b0 : v 79 := Classical.byContradiction fun u => c2087 h u a4
  have b1 : v 82 := Classical.byContradiction fun u => h.c1470 a2 b0 u
  have b2 : ¬v 51 := fun u => c2084 h u a4
  have b3 : v 81 := Classical.byContradiction fun u => c2046 h u a4 b2
  have b4 : v 65 := Classical.byContradiction fun u => c2107 h u a0 a2 a4
  have b5 : ¬v 35 := fun u => c2089 h u b4
  have b6 : ¬v 76 := fun u => c2108 h u b4
  have b7 : ¬v 77 := fun u => h.c1478 b6 u a1
  have b8 : v 207 := Classical.byContradiction fun u => h.c1474 a2 b7 b0 b1 u
  have b9 : v 83 := Classical.byContradiction fun u => c2104 h u b6 b8 b7 a1 b1 a4
  have b10 : ¬v 70 := fun u => c2109 h u b9
  have b11 : ¬v 53 := fun u => h.c1156 b2 u b10
  have b12 : ¬v 60 := fun u => h.c1158 b2 u b10
  have b13 : v 202 := Classical.byContradiction fun u => h.c1414 a4 b10 a3 b3 u
  have b14 : v 181 := Classical.byContradiction fun u => h.c1161 b2 b11 b12 b10 u
  have b15 : ¬v 62 := fun u => c2091 h u b13 b14 b12 b11 a3 a4
  have b16 : v 32 := Classical.byContradiction fun u => c2110 h u b15
  have b17 : v 29 := Classical.byContradiction fun u => c1783 h u b2 b10
  exact c2102 h b16 b5 b17 a0 a4

private theorem c2112 : ¬v 80 → ¬v 75 → v 72 → ¬v 69 → False := by
  intro a0 a1 a2 a3
  have b0 : v 78 := Classical.byContradiction fun u => c2085 h u a3
  have b1 : ¬v 51 := fun u => c2084 h u a3
  have b2 : ¬v 52 := fun u => h.c1144 b1 u a3
  have b3 : v 50 := Classical.byContradiction fun u => c2111 h u a0 a1 a2 a3
  have b4 : ¬v 67 := fun u => c1748 h b3 u
  have b5 : ¬v 29 := fun u => c1788 h u b3
  have b6 : ¬v 68 := fun u => c1791 h u b3
  have b7 : v 73 := Classical.byContradiction fun u => c1835 h u b5 b2
  exact c2078 h a0 b6 b4 b0 b7 a2

private theorem c2113 : ¬v 29 → ¬v 69 → False := by
  intro a0 a1
  have b0 : ¬v 51 := fun u => c2084 h u a1
  have b1 : ¬v 59 := fun u => h.c1146 b0 u a1
  have b2 : ¬v 52 := fun u => h.c1144 b0 u a1
  have b3 : v 180 := Classical.byContradiction fun u => h.c1149 b0 b2 b1 a1 u
  have b4 : ¬v 36 := fun u => h.c690 a0 u b0
  have b5 : ¬v 31 := fun u => h.c688 a0 u b0
  have b6 : ¬v 37 := fun u => h.c702 a0 u b2
  have b7 : ¬v 32 := fun u => h.c700 a0 u b2
  have b8 : ¬v 44 := fun u => h.c906 b4 u a1
  have b9 : v 142 := Classical.byContradiction fun u => h.c693 a0 b5 b4 b0 u
  have b10 : v 160 := Classical.byContradiction fun u => h.c909 b4 b6 b8 a1 u
  have b11 : v 150 := Classical.byContradiction fun u => h.c789 b5 b7 b8 b1 u
  have b12 : v 143 := Classical.byContradiction fun u => h.c705 a0 b7 b6 b2 u
  exact h.c1587 b9 b12 b11 b10 b3

private theorem c2114 : ¬v 75 → v 72 → ¬v 69 → False := by
  intro a0 a1 a2
  have b0 : v 29 := Classical.byContradiction fun u => c2113 h u a2
  have b1 : ¬v 50 := fun u => c1788 h b0 u
  have b2 : ¬v 51 := fun u => c2084 h u a2
  have b3 : v 81 := Classical.byContradiction fun u => c2046 h u a2 b2
  have b4 : v 80 := Classical.byContradiction fun u => c2112 h u a0 a1 a2
  have b5 : ¬v 67 := fun u => c1955 h u b4
  have b6 : v 65 := Classical.byContradiction fun u => c2107 h u b1 a0 a2
  have b7 : ¬v 53 := fun u => h.c1120 b1 u b5
  have b8 : ¬v 35 := fun u => c2089 h u b6
  have b9 : ¬v 70 := fun u => h.c1345 b6 b5 u
  have b10 : ¬v 60 := fun u => h.c1160 b7 u b9
  have b11 : ¬v 32 := fun u => c2102 h u b8 b0 b1 a2
  have b12 : v 202 := Classical.byContradiction fun u => h.c1414 a2 b9 a1 b3 u
  have b13 : v 181 := Classical.byContradiction fun u => h.c1161 b2 b7 b10 b9 u
  have b14 : v 62 := Classical.byContradiction fun u => c2110 h b11 u
  exact c2091 h b14 b12 b13 b10 b7 a1 a2

private theorem c2115 : v 75 → ¬v 69 → False := by
  intro a0 a1
  have b0 : v 78 := Classical.byContradiction fun u => c2085 h u a1
  have b1 : v 134 := Classical.byContradiction fun u => c2012 h b0 u
  have b2 : ¬v 51 := fun u => c2084 h u a1
  have b3 : v 81 := Classical.byContradiction fun u => c2046 h u a1 b2
  have b4 : v 137 := Classical.byContradiction fun u => c2015 h b3 u
  have b5 : v 131 := Classical.byContradiction fun u => c2009 h a0 u
  have b6 : v 76 := Classical.byContradiction fun u => h.c1455 a0 u b3
  have b7 : v 206 := Classical.byContradiction fun u => c1694 h a0 b0 b3 u
  have b8 : ¬v 132 := fun u => h.c1578 b5 u b1 b4 b7
  exact c2010 h b6 b8

private theorem c2116 : ¬v 51 → ¬v 69 → False := by
  intro a0 a1
  have b0 : ¬v 84 := fun u => c2053 h u
  have b1 : ¬v 52 := fun u => h.c1144 a0 u a1
  have b2 : ¬v 75 := fun u => c2115 h u a1
  have b3 : ¬v 72 := fun u => c2114 h b2 u a1
  have b4 : v 205 := Classical.byContradiction fun u => c1893 h b3 b0 u
  exact c1780 h b1 b0 b3 b4

private theorem c2117 : ¬v 69 → False := by
  intro a0
  have b0 : ¬v 51 := fun u => c2084 h u a0
  exact c2116 h b0 a0

private theorem c2119 : v 51 → False := by
  intro a0
  have b0 : v 69 := Classical.byContradiction fun u => c2117 h u
  exact c1754 h b0 a0

private theorem c2120 : v 81 → False := by
  intro a0
  have b0 : v 69 := Classical.byContradiction fun u => c2117 h u
  exact c1868 h a0 b0

private theorem c2121 : v 82 → False := by
  intro a0
  have b0 : v 69 := Classical.byContradiction fun u => c2117 h u
  exact c1936 h a0 b0

private theorem c2122 : v 36 → False := by
  intro a0
  have b0 : v 69 := Classical.byContradiction fun u => c2117 h u
  exact c1947 h a0 b0

private theorem c2123 : v 83 → False := by
  intro a0
  have b0 : ¬v 81 := fun u => c2120 h u
  have b1 : ¬v 84 := fun u => c2053 h u
  exact h.c1506 b0 a0 b1

private theorem c2124 : ¬v 210 → False := by
  intro a0
  have b0 : ¬v 83 := fun u => c2123 h u
  have b1 : ¬v 81 := fun u => c2120 h u
  have b2 : ¬v 82 := fun u => c2121 h u
  have b3 : ¬v 84 := fun u => c2053 h u
  exact h.c1509 b1 b2 b0 b3 a0

private theorem c2125 : ¬v 59 → False := by
  intro a0
  have b0 : v 210 := Classical.byContradiction fun u => c2124 h u
  have b1 : ¬v 84 := fun u => c2053 h u
  have b2 : ¬v 81 := fun u => c2120 h u
  exact c1746 h b1 a0 b2 b0

private theorem c2126 : ¬v 44 → False := by
  intro a0
  have b0 : v 210 := Classical.byContradiction fun u => c2124 h u
  have b1 : ¬v 84 := fun u => c2053 h u
  have b2 : ¬v 81 := fun u => c2120 h u
  exact c1808 h a0 b2 b1 b0

private theorem c2128 : v 31 → False := by
  intro a0
  have b0 : v 59 := Classical.byContradiction fun u => c2125 h u
  exact c1847 h b0 a0

private theorem c2130 : ¬v 60 → False := by
  intro a0
  have b0 : ¬v 31 := fun u => c2128 h u
  have b1 : ¬v 83 := fun u => c2123 h u
  exact c1807 h a0 b0 b1

private theorem c2132 : ¬v 70 → False := by
  intro a0
  have b0 : v 60 := Classical.byContradiction fun u => c2130 h u
  have b1 : ¬v 51 := fun u => c2119 h u
  exact h.c1158 b1 b0 a0

private theorem c2134 : ¬v 72 → False := by
  intro a0
  have b0 : ¬v 81 := fun u => c2120 h u
  have b1 : ¬v 84 := fun u => c2053 h u
  have b2 : ¬v 51 := fun u => c2119 h u
  have b3 : v 69 := Classical.byContradiction fun u => c2117 h u
  have b4 : ¬v 83 := fun u => c2123 h u
  have b5 : v 70 := Classical.byContradiction fun u => c2132 h u
  have b6 : v 210 := Classical.byContradiction fun u => c2124 h u
  have b7 : ¬v 73 := fun u => h.c1444 a0 u b1
  have b8 : ¬v 74 := fun u => h.c1446 a0 u b1
  have b9 : v 205 := Classical.byContradiction fun u => c1893 h a0 b1 u
  have b10 : v 202 := Classical.byContradiction fun u => h.c1415 b3 b5 a0 b0 u
  have b11 : v 52 := Classical.byContradiction fun u => c1780 h u b1 a0 b9
  have b12 : ¬v 29 := fun u => c1778 h u b11
  have b13 : v 71 := Classical.byContradiction fun u => c1818 h u b12 b2
  have b14 : v 203 := Classical.byContradiction fun u => c1925 h b7 u b13 b3
  have b15 : v 204 := Classical.byContradiction fun u => h.c1439 b5 b13 b8 b4 u
  exact h.c1637 b10 b14 b15 b9 b6

private theorem c2136 : v 52 → False := by
  intro a0
  have b0 : v 72 := Classical.byContradiction fun u => c2134 h u
  exact c1810 h a0 b0

private theorem c2137 : ¬v 29 → False := by
  intro a0
  have b0 : ¬v 52 := fun u => c2136 h u
  have b1 : v 44 := Classical.byContradiction fun u => c2126 h u
  have b2 : v 59 := Classical.byContradiction fun u => c2125 h u
  have b3 : v 69 := Classical.byContradiction fun u => c2117 h u
  exact c1809 h b0 a0 b1 b2 b3

private theorem c2139 : ¬v 66 → False := by
  intro a0
  have b0 : ¬v 52 := fun u => c2136 h u
  have b1 : v 69 := Classical.byContradiction fun u => c2117 h u
  have b2 : ¬v 84 := fun u => c2053 h u
  have b3 : v 210 := Classical.byContradiction fun u => c2124 h u
  exact c1896 h b1 a0 b0 b2 b3

private theorem c2141 : v 50 → False := by
  intro a0
  have b0 : v 29 := Classical.byContradiction fun u => c2137 h u
  exact c1788 h b0 a0

private theorem c2143 : v 78 → False := by
  intro a0
  have b0 : v 66 := Classical.byContradiction fun u => c2139 h u
  exact c2086 h b0 a0

private theorem c2144 : v 35 → False := by
  intro a0
  have b0 : v 66 := Classical.byContradiction fun u => c2139 h u
  exact c2042 h a0 b0

private theorem c2146 : ¬v 206 → False := by
  intro a0
  have b0 : ¬v 50 := fun u => c2141 h u
  have b1 : v 69 := Classical.byContradiction fun u => c2117 h u
  have b2 : v 72 := Classical.byContradiction fun u => c2134 h u
  have b3 : v 59 := Classical.byContradiction fun u => c2125 h u
  exact c1812 h b2 b3 b0 b1 a0

private theorem c2147 : v 79 → False := by
  intro a0
  have b0 : ¬v 78 := fun u => c2143 h u
  have b1 : ¬v 84 := fun u => c2053 h u
  exact h.c1492 b0 a0 b1

private theorem c2148 : v 80 → False := by
  intro a0
  have b0 : ¬v 78 := fun u => c2143 h u
  have b1 : ¬v 84 := fun u => c2053 h u
  exact h.c1494 b0 a0 b1

private theorem c2149 : ¬v 209 → False := by
  intro a0
  have b0 : ¬v 78 := fun u => c2143 h u
  have b1 : ¬v 80 := fun u => c2148 h u
  have b2 : ¬v 79 := fun u => c2147 h u
  have b3 : ¬v 84 := fun u => c2053 h u
  exact h.c1497 b0 b2 b1 b3 a0

private theorem c2160 : v 77 → v 75 → False := by
  intro a0 a1
  have b0 : v 69 := Classical.byContradiction fun u => c2117 h u
  have b1 : ¬v 50 := fun u => c2141 h u
  have b2 : ¬v 80 := fun u => c2148 h u
  have b3 : ¬v 83 := fun u => c2123 h u
  have b4 : ¬v 79 := fun u => c2147 h u
  have b5 : ¬v 82 := fun u => c2121 h u
  have b6 : v 210 := Classical.byContradiction fun u => c2124 h u
  have b7 : v 209 := Classical.byContradiction fun u => c2149 h u
  have b8 : v 206 := Classical.byContradiction fun u => c2146 h u
  have b9 : ¬v 65 := fun u => c2026 h u a1 b0
  have b10 : v 76 := Classical.byContradiction fun u => c2027 h b9 u b1
  have b11 : v 208 := Classical.byContradiction fun u => h.c1487 b10 a0 b2 b3 u
  have b12 : v 207 := Classical.byContradiction fun u => h.c1475 a1 a0 b4 b5 u
  exact h.c1638 b8 b12 b11 b7 b6

private theorem c2161 : ¬v 68 → ¬v 39 → v 75 → False := by
  intro a0 a1 a2
  have b0 : v 69 := Classical.byContradiction fun u => c2117 h u
  have b1 : ¬v 35 := fun u => c2144 h u
  have b2 : ¬v 36 := fun u => c2122 h u
  have b3 : ¬v 65 := fun u => c2026 h u a2 b0
  have b4 : ¬v 40 := fun u => h.c860 b2 u b3
  have b5 : ¬v 77 := fun u => c2160 h u a2
  have b6 : ¬v 46 := fun u => h.c1002 b4 u b5
  have b7 : v 198 := Classical.byContradiction fun u => c1702 h b5 b3 u
  have b8 : v 156 := Classical.byContradiction fun u => h.c861 b1 b2 b4 b3 u
  have b9 : ¬v 43 := fun u => h.c894 b1 u a0
  have b10 : v 159 := Classical.byContradiction fun u => h.c897 b1 a1 b9 a0 u
  have b11 : ¬v 71 := fun u => h.c1364 a0 u b5
  have b12 : v 168 := Classical.byContradiction fun u => h.c1005 b4 b9 b6 b5 u
  have b13 : ¬v 162 := fun u => h.c1605 b8 b10 u b12 b7
  exact h.c933 b2 a1 b6 b11 b13

private theorem c2162 : v 75 → False := by
  intro a0
  have b0 : v 69 := Classical.byContradiction fun u => c2117 h u
  have b1 : ¬v 36 := fun u => c2122 h u
  have b2 : ¬v 65 := fun u => c2026 h u a0 b0
  have b3 : ¬v 40 := fun u => h.c860 b1 u b2
  have b4 : ¬v 77 := fun u => c2160 h u a0
  have b5 : ¬v 46 := fun u => h.c1002 b3 u b4
  have b6 : ¬v 68 := fun u => h.c1360 b2 u b4
  have b7 : ¬v 39 := fun u => h.c926 b1 u b5
  exact c2161 h b6 b7 a0

private theorem c2164 : v 76 → False := by
  intro a0
  have b0 : ¬v 75 := fun u => c2162 h u
  have b1 : ¬v 81 := fun u => c2120 h u
  exact h.c1456 b0 a0 b1

private theorem c2167 : v 77 → False := by
  intro a0
  have b0 : ¬v 75 := fun u => c2162 h u
  have b1 : ¬v 82 := fun u => c2121 h u
  exact h.c1468 b0 a0 b1

private theorem c2170 : ¬v 208 → False := by
  intro a0
  have b0 : ¬v 76 := fun u => c2164 h u
  have b1 : ¬v 80 := fun u => c2148 h u
  have b2 : ¬v 77 := fun u => c2167 h u
  have b3 : ¬v 83 := fun u => c2123 h u
  exact h.c1485 b0 b2 b1 b3 a0

private theorem c2176 : ¬v 207 → False := by
  intro a0
  have b0 : ¬v 77 := fun u => c2167 h u
  have b1 : ¬v 79 := fun u => c2147 h u
  have b2 : ¬v 82 := fun u => c2121 h u
  have b3 : ¬v 75 := fun u => c2162 h u
  exact h.c1473 b3 b0 b1 b2 a0

theorem impossible : False := by
  have b0 : v 208 := Classical.byContradiction fun u => c2170 h u
  have b1 : v 207 := Classical.byContradiction fun u => c2176 h u
  have b2 : v 206 := Classical.byContradiction fun u => c2146 h u
  have b3 : v 209 := Classical.byContradiction fun u => c2149 h u
  have b4 : v 210 := Classical.byContradiction fun u => c2124 h u
  exact h.c1638 b2 b1 b0 b3 b4
end

def Quartet (o : Fin 9 → Fin 9 → Fin 9 → Prop) (a b c d : Fin 9) : Prop :=
  (o a b c ↔ o a b d) ∧ (o a c d ↔ o b c d)

def Between (a b c : Prop) : Prop := (a → c → b) ∧ (¬ a → ¬ c → ¬ b)

set_option maxHeartbeats 5000000 in
theorem pentagon (o : Fin 9 → Fin 9 → Fin 9 → Prop)
    (ord : ∀ a b c d : Fin 9, a < b → b < c → c < d →
      let A := o a b c
      let B := o a b d
      let C := o a c d
      let D := o b c d
      Between A B C ∧ Between A B D ∧ Between A C D ∧ Between B C D)
    (pivot : ∀ i j : Fin 9, 0 < i → i < j → o 0 i j)
    : ∃ a b c d e : Fin 9, a < b ∧ b < c ∧ c < d ∧ d < e ∧
      Quartet o a b c d ∧ Quartet o a b c e ∧ Quartet o a b d e ∧
      Quartet o a c d e ∧ Quartet o b c d e := by
  classical
  by_contra no
  let v : ℕ → Prop := fun i ↦ (#[
    o 0 1 2,
    o 0 1 3,
    o 0 1 4,
    o 0 1 5,
    o 0 1 6,
    o 0 1 7,
    o 0 1 8,
    o 0 2 3,
    o 0 2 4,
    o 0 2 5,
    o 0 2 6,
    o 0 2 7,
    o 0 2 8,
    o 0 3 4,
    o 0 3 5,
    o 0 3 6,
    o 0 3 7,
    o 0 3 8,
    o 0 4 5,
    o 0 4 6,
    o 0 4 7,
    o 0 4 8,
    o 0 5 6,
    o 0 5 7,
    o 0 5 8,
    o 0 6 7,
    o 0 6 8,
    o 0 7 8,
    o 1 2 3,
    o 1 2 4,
    o 1 2 5,
    o 1 2 6,
    o 1 2 7,
    o 1 2 8,
    o 1 3 4,
    o 1 3 5,
    o 1 3 6,
    o 1 3 7,
    o 1 3 8,
    o 1 4 5,
    o 1 4 6,
    o 1 4 7,
    o 1 4 8,
    o 1 5 6,
    o 1 5 7,
    o 1 5 8,
    o 1 6 7,
    o 1 6 8,
    o 1 7 8,
    o 2 3 4,
    o 2 3 5,
    o 2 3 6,
    o 2 3 7,
    o 2 3 8,
    o 2 4 5,
    o 2 4 6,
    o 2 4 7,
    o 2 4 8,
    o 2 5 6,
    o 2 5 7,
    o 2 5 8,
    o 2 6 7,
    o 2 6 8,
    o 2 7 8,
    o 3 4 5,
    o 3 4 6,
    o 3 4 7,
    o 3 4 8,
    o 3 5 6,
    o 3 5 7,
    o 3 5 8,
    o 3 6 7,
    o 3 6 8,
    o 3 7 8,
    o 4 5 6,
    o 4 5 7,
    o 4 5 8,
    o 4 6 7,
    o 4 6 8,
    o 4 7 8,
    o 5 6 7,
    o 5 6 8,
    o 5 7 8,
    o 6 7 8,
    Quartet o 0 1 2 3,
    Quartet o 0 1 2 4,
    Quartet o 0 1 2 5,
    Quartet o 0 1 2 6,
    Quartet o 0 1 2 7,
    Quartet o 0 1 2 8,
    Quartet o 0 1 3 4,
    Quartet o 0 1 3 5,
    Quartet o 0 1 3 6,
    Quartet o 0 1 3 7,
    Quartet o 0 1 3 8,
    Quartet o 0 1 4 5,
    Quartet o 0 1 4 6,
    Quartet o 0 1 4 7,
    Quartet o 0 1 4 8,
    Quartet o 0 1 5 6,
    Quartet o 0 1 5 7,
    Quartet o 0 1 5 8,
    Quartet o 0 1 6 7,
    Quartet o 0 1 6 8,
    Quartet o 0 1 7 8,
    Quartet o 0 2 3 4,
    Quartet o 0 2 3 5,
    Quartet o 0 2 3 6,
    Quartet o 0 2 3 7,
    Quartet o 0 2 3 8,
    Quartet o 0 2 4 5,
    Quartet o 0 2 4 6,
    Quartet o 0 2 4 7,
    Quartet o 0 2 4 8,
    Quartet o 0 2 5 6,
    Quartet o 0 2 5 7,
    Quartet o 0 2 5 8,
    Quartet o 0 2 6 7,
    Quartet o 0 2 6 8,
    Quartet o 0 2 7 8,
    Quartet o 0 3 4 5,
    Quartet o 0 3 4 6,
    Quartet o 0 3 4 7,
    Quartet o 0 3 4 8,
    Quartet o 0 3 5 6,
    Quartet o 0 3 5 7,
    Quartet o 0 3 5 8,
    Quartet o 0 3 6 7,
    Quartet o 0 3 6 8,
    Quartet o 0 3 7 8,
    Quartet o 0 4 5 6,
    Quartet o 0 4 5 7,
    Quartet o 0 4 5 8,
    Quartet o 0 4 6 7,
    Quartet o 0 4 6 8,
    Quartet o 0 4 7 8,
    Quartet o 0 5 6 7,
    Quartet o 0 5 6 8,
    Quartet o 0 5 7 8,
    Quartet o 0 6 7 8,
    Quartet o 1 2 3 4,
    Quartet o 1 2 3 5,
    Quartet o 1 2 3 6,
    Quartet o 1 2 3 7,
    Quartet o 1 2 3 8,
    Quartet o 1 2 4 5,
    Quartet o 1 2 4 6,
    Quartet o 1 2 4 7,
    Quartet o 1 2 4 8,
    Quartet o 1 2 5 6,
    Quartet o 1 2 5 7,
    Quartet o 1 2 5 8,
    Quartet o 1 2 6 7,
    Quartet o 1 2 6 8,
    Quartet o 1 2 7 8,
    Quartet o 1 3 4 5,
    Quartet o 1 3 4 6,
    Quartet o 1 3 4 7,
    Quartet o 1 3 4 8,
    Quartet o 1 3 5 6,
    Quartet o 1 3 5 7,
    Quartet o 1 3 5 8,
    Quartet o 1 3 6 7,
    Quartet o 1 3 6 8,
    Quartet o 1 3 7 8,
    Quartet o 1 4 5 6,
    Quartet o 1 4 5 7,
    Quartet o 1 4 5 8,
    Quartet o 1 4 6 7,
    Quartet o 1 4 6 8,
    Quartet o 1 4 7 8,
    Quartet o 1 5 6 7,
    Quartet o 1 5 6 8,
    Quartet o 1 5 7 8,
    Quartet o 1 6 7 8,
    Quartet o 2 3 4 5,
    Quartet o 2 3 4 6,
    Quartet o 2 3 4 7,
    Quartet o 2 3 4 8,
    Quartet o 2 3 5 6,
    Quartet o 2 3 5 7,
    Quartet o 2 3 5 8,
    Quartet o 2 3 6 7,
    Quartet o 2 3 6 8,
    Quartet o 2 3 7 8,
    Quartet o 2 4 5 6,
    Quartet o 2 4 5 7,
    Quartet o 2 4 5 8,
    Quartet o 2 4 6 7,
    Quartet o 2 4 6 8,
    Quartet o 2 4 7 8,
    Quartet o 2 5 6 7,
    Quartet o 2 5 6 8,
    Quartet o 2 5 7 8,
    Quartet o 2 6 7 8,
    Quartet o 3 4 5 6,
    Quartet o 3 4 5 7,
    Quartet o 3 4 5 8,
    Quartet o 3 4 6 7,
    Quartet o 3 4 6 8,
    Quartet o 3 4 7 8,
    Quartet o 3 5 6 7,
    Quartet o 3 5 6 8,
    Quartet o 3 5 7 8,
    Quartet o 3 6 7 8,
    Quartet o 4 5 6 7,
    Quartet o 4 5 6 8,
    Quartet o 4 5 7 8,
    Quartet o 4 6 7 8,
    Quartet o 5 6 7 8] : Array Prop)[i-1]?.getD False
  apply impossible (v := v)
  constructor
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 1 2 3 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 1 2 4 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 1 2 5 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 1 2 6 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 1 2 7 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 1 2 8 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 1 3 4 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 1 3 5 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 1 3 6 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 1 4 5 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 1 4 6 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 1 5 6 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 1 5 7 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 1 6 7 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 1 6 8 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 2 3 4 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 2 3 5 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 2 3 6 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 2 3 7 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 2 3 8 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 2 4 5 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 2 4 6 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 2 4 7 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 2 4 8 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 2 5 6 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 2 5 7 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 2 5 8 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 2 6 7 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 2 6 8 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 2 7 8 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 3 4 5 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 3 4 6 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 3 4 7 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 3 4 8 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 3 5 6 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 3 5 7 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 3 5 8 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 3 6 7 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 3 6 8 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 3 7 8 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 4 5 6 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 4 5 7 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 4 5 8 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 4 6 7 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 4 6 8 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 4 7 8 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 5 6 7 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 5 6 8 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 5 7 8 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 0 6 7 8 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun nx y nz ↦ (ord 1 2 3 4 (by decide) (by decide) (by decide)).1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 1 2 3 4 (by decide) (by decide) (by decide)).2.1.1 x z)
  · exact fun nx y nz ↦ (ord 1 2 3 4 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 1 2 3 4 (by decide) (by decide) (by decide)).2.2.1.1 x z)
  · exact fun nx y nz ↦ (ord 1 2 3 4 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun nx y nz ↦ (ord 1 2 3 4 (by decide) (by decide) (by decide)).2.2.2.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 2 3 4 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 2 3 4 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 2 3 4 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 2 3 4 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun x ny z ↦ ny ((ord 1 2 3 5 (by decide) (by decide) (by decide)).1.1 x z)
  · exact fun x ny z ↦ ny ((ord 1 2 3 5 (by decide) (by decide) (by decide)).2.1.1 x z)
  · exact fun nx y nz ↦ (ord 1 2 3 5 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 1 2 3 5 (by decide) (by decide) (by decide)).2.2.1.1 x z)
  · exact fun nx y nz ↦ (ord 1 2 3 5 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 2 3 5 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 2 3 5 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 2 3 5 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 2 3 5 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun x ny z ↦ ny ((ord 1 2 3 6 (by decide) (by decide) (by decide)).1.1 x z)
  · exact fun x ny z ↦ ny ((ord 1 2 3 6 (by decide) (by decide) (by decide)).2.1.1 x z)
  · exact fun nx y nz ↦ (ord 1 2 3 6 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun nx y nz ↦ (ord 1 2 3 6 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 1 2 3 6 (by decide) (by decide) (by decide)).2.2.2.1 x z)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 2 3 6 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 2 3 6 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 2 3 6 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 2 3 6 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun nx y nz ↦ (ord 1 2 3 7 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 1 2 3 7 (by decide) (by decide) (by decide)).2.2.1.1 x z)
  · exact fun nx y nz ↦ (ord 1 2 3 7 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 2 3 7 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun nx y nz ↦ (ord 1 2 3 8 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun nx y nz ↦ (ord 1 2 3 8 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 2 3 8 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun x ny z ↦ ny ((ord 1 2 4 5 (by decide) (by decide) (by decide)).1.1 x z)
  · exact fun nx y nz ↦ (ord 1 2 4 5 (by decide) (by decide) (by decide)).1.2 nx nz y
  · exact fun nx y nz ↦ (ord 1 2 4 5 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 1 2 4 5 (by decide) (by decide) (by decide)).2.2.1.1 x z)
  · exact fun nx y nz ↦ (ord 1 2 4 5 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun nx y nz ↦ (ord 1 2 4 5 (by decide) (by decide) (by decide)).2.2.2.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 2 4 5 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 2 4 5 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 2 4 5 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 2 4 5 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun x ny z ↦ ny ((ord 1 2 4 6 (by decide) (by decide) (by decide)).1.1 x z)
  · exact fun nx y nz ↦ (ord 1 2 4 6 (by decide) (by decide) (by decide)).1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 1 2 4 6 (by decide) (by decide) (by decide)).2.1.1 x z)
  · exact fun nx y nz ↦ (ord 1 2 4 6 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 1 2 4 6 (by decide) (by decide) (by decide)).2.2.1.1 x z)
  · exact fun nx y nz ↦ (ord 1 2 4 6 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 2 4 6 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 2 4 6 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 2 4 6 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 2 4 6 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun nx y nz ↦ (ord 1 2 4 7 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun nx y nz ↦ (ord 1 2 4 7 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 2 4 7 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun nx y nz ↦ (ord 1 2 4 8 (by decide) (by decide) (by decide)).1.2 nx nz y
  · exact fun nx y nz ↦ (ord 1 2 4 8 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun nx y nz ↦ (ord 1 2 4 8 (by decide) (by decide) (by decide)).2.2.2.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 2 4 8 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun x ny z ↦ ny ((ord 1 2 5 6 (by decide) (by decide) (by decide)).2.1.1 x z)
  · exact fun nx y nz ↦ (ord 1 2 5 6 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 1 2 5 6 (by decide) (by decide) (by decide)).2.2.1.1 x z)
  · exact fun nx y nz ↦ (ord 1 2 5 6 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 2 5 6 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 2 5 6 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 2 5 6 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun nx y nz ↦ (ord 1 2 5 7 (by decide) (by decide) (by decide)).1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 1 2 5 7 (by decide) (by decide) (by decide)).2.1.1 x z)
  · exact fun nx y nz ↦ (ord 1 2 5 7 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 1 2 5 7 (by decide) (by decide) (by decide)).2.2.1.1 x z)
  · exact fun nx y nz ↦ (ord 1 2 5 7 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 2 5 7 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 2 5 7 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 2 5 7 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun nx y nz ↦ (ord 1 2 5 8 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun nx y nz ↦ (ord 1 2 5 8 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 2 5 8 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun nx y nz ↦ (ord 1 2 6 7 (by decide) (by decide) (by decide)).1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 1 2 6 7 (by decide) (by decide) (by decide)).2.1.1 x z)
  · exact fun nx y nz ↦ (ord 1 2 6 7 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 1 2 6 7 (by decide) (by decide) (by decide)).2.2.1.1 x z)
  · exact fun nx y nz ↦ (ord 1 2 6 7 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 2 6 7 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 2 6 7 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun x ny z ↦ ny ((ord 1 2 6 8 (by decide) (by decide) (by decide)).2.1.1 x z)
  · exact fun nx y nz ↦ (ord 1 2 6 8 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 1 2 6 8 (by decide) (by decide) (by decide)).2.2.1.1 x z)
  · exact fun nx y nz ↦ (ord 1 2 6 8 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 2 6 8 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 2 6 8 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun nx y nz ↦ (ord 1 2 7 8 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun nx y nz ↦ (ord 1 2 7 8 (by decide) (by decide) (by decide)).2.2.2.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 2 7 8 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun x ny z ↦ ny ((ord 1 3 4 5 (by decide) (by decide) (by decide)).2.1.1 x z)
  · exact fun nx y nz ↦ (ord 1 3 4 5 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 1 3 4 5 (by decide) (by decide) (by decide)).2.2.1.1 x z)
  · exact fun nx y nz ↦ (ord 1 3 4 5 (by decide) (by decide) (by decide)).2.2.2.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 3 4 5 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 3 4 5 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 3 4 5 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 3 4 5 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun x ny z ↦ ny ((ord 1 3 4 6 (by decide) (by decide) (by decide)).1.1 x z)
  · exact fun nx y nz ↦ (ord 1 3 4 6 (by decide) (by decide) (by decide)).1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 1 3 4 6 (by decide) (by decide) (by decide)).2.1.1 x z)
  · exact fun nx y nz ↦ (ord 1 3 4 6 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 1 3 4 6 (by decide) (by decide) (by decide)).2.2.1.1 x z)
  · exact fun nx y nz ↦ (ord 1 3 4 6 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun nx y nz ↦ (ord 1 3 4 6 (by decide) (by decide) (by decide)).2.2.2.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 3 4 6 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 3 4 6 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 3 4 6 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 3 4 6 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun nx y nz ↦ (ord 1 3 4 7 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun nx y nz ↦ (ord 1 3 4 7 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 3 4 7 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun nx y nz ↦ (ord 1 3 4 8 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun nx y nz ↦ (ord 1 3 4 8 (by decide) (by decide) (by decide)).2.2.2.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 3 4 8 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun x ny z ↦ ny ((ord 1 3 5 6 (by decide) (by decide) (by decide)).2.1.1 x z)
  · exact fun nx y nz ↦ (ord 1 3 5 6 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 1 3 5 6 (by decide) (by decide) (by decide)).2.2.1.1 x z)
  · exact fun nx y nz ↦ (ord 1 3 5 6 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 1 3 5 6 (by decide) (by decide) (by decide)).2.2.2.1 x z)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 3 5 6 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 3 5 6 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 3 5 6 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 3 5 6 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun nx y nz ↦ (ord 1 3 5 7 (by decide) (by decide) (by decide)).1.2 nx nz y
  · exact fun nx y nz ↦ (ord 1 3 5 7 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun nx y nz ↦ (ord 1 3 5 7 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 3 5 7 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun nx y nz ↦ (ord 1 3 5 8 (by decide) (by decide) (by decide)).1.2 nx nz y
  · exact fun nx y nz ↦ (ord 1 3 5 8 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun nx y nz ↦ (ord 1 3 5 8 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 3 5 8 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun nx y nz ↦ (ord 1 3 6 7 (by decide) (by decide) (by decide)).1.2 nx nz y
  · exact fun nx y nz ↦ (ord 1 3 6 7 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 3 6 7 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun nx y nz ↦ (ord 1 3 6 8 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun nx y nz ↦ (ord 1 3 6 8 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 3 6 8 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun nx y nz ↦ (ord 1 3 7 8 (by decide) (by decide) (by decide)).1.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 3 7 8 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun nx y nz ↦ (ord 1 4 5 6 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun nx y nz ↦ (ord 1 4 5 6 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 4 5 6 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 4 5 6 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun nx y nz ↦ (ord 1 4 5 7 (by decide) (by decide) (by decide)).1.2 nx nz y
  · exact fun nx y nz ↦ (ord 1 4 5 7 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun nx y nz ↦ (ord 1 4 5 7 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun nx y nz ↦ (ord 1 4 5 7 (by decide) (by decide) (by decide)).2.2.2.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 4 5 7 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 4 5 7 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun nx y nz ↦ (ord 1 4 5 8 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 4 5 8 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun nx y nz ↦ (ord 1 4 6 7 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun nx y nz ↦ (ord 1 4 6 7 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun nx y nz ↦ (ord 1 4 6 7 (by decide) (by decide) (by decide)).2.2.2.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 4 6 7 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun nx y nz ↦ (ord 1 4 6 8 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun nx y nz ↦ (ord 1 4 6 8 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 4 6 8 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun nx y nz ↦ (ord 1 4 7 8 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun nx y nz ↦ (ord 1 4 7 8 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 4 7 8 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun x ny z ↦ ny ((ord 1 5 6 7 (by decide) (by decide) (by decide)).1.1 x z)
  · exact fun nx y nz ↦ (ord 1 5 6 7 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun nx y nz ↦ (ord 1 5 6 7 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun nx y nz ↦ (ord 1 5 6 7 (by decide) (by decide) (by decide)).2.2.2.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 5 6 7 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun nx y nz ↦ (ord 1 5 6 8 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun nx y nz ↦ (ord 1 5 6 8 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 5 6 8 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun nx y nz ↦ (ord 1 5 7 8 (by decide) (by decide) (by decide)).1.2 nx nz y
  · exact fun nx y nz ↦ (ord 1 5 7 8 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 5 7 8 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun nx y nz ↦ (ord 1 6 7 8 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 1 6 7 8 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun x ny z ↦ ny ((ord 2 3 4 5 (by decide) (by decide) (by decide)).2.1.1 x z)
  · exact fun nx y nz ↦ (ord 2 3 4 5 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun nx y nz ↦ (ord 2 3 4 5 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 2 3 4 5 (by decide) (by decide) (by decide)).2.2.2.1 x z)
  · exact fun nx y nz ↦ (ord 2 3 4 5 (by decide) (by decide) (by decide)).2.2.2.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 3 4 5 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 3 4 5 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 3 4 5 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 3 4 5 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun x ny z ↦ ny ((ord 2 3 4 6 (by decide) (by decide) (by decide)).1.1 x z)
  · exact fun nx y nz ↦ (ord 2 3 4 6 (by decide) (by decide) (by decide)).1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 2 3 4 6 (by decide) (by decide) (by decide)).2.1.1 x z)
  · exact fun nx y nz ↦ (ord 2 3 4 6 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 2 3 4 6 (by decide) (by decide) (by decide)).2.2.1.1 x z)
  · exact fun nx y nz ↦ (ord 2 3 4 6 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun nx y nz ↦ (ord 2 3 4 6 (by decide) (by decide) (by decide)).2.2.2.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 3 4 6 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 3 4 6 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 3 4 6 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 3 4 6 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun nx y nz ↦ (ord 2 3 4 7 (by decide) (by decide) (by decide)).1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 2 3 4 7 (by decide) (by decide) (by decide)).2.1.1 x z)
  · exact fun nx y nz ↦ (ord 2 3 4 7 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 2 3 4 7 (by decide) (by decide) (by decide)).2.2.1.1 x z)
  · exact fun nx y nz ↦ (ord 2 3 4 7 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 2 3 4 7 (by decide) (by decide) (by decide)).2.2.2.1 x z)
  · exact fun nx y nz ↦ (ord 2 3 4 7 (by decide) (by decide) (by decide)).2.2.2.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 3 4 7 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 3 4 7 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 3 4 7 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 3 4 7 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun x ny z ↦ ny ((ord 2 3 4 8 (by decide) (by decide) (by decide)).2.1.1 x z)
  · exact fun nx y nz ↦ (ord 2 3 4 8 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun nx y nz ↦ (ord 2 3 4 8 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 2 3 4 8 (by decide) (by decide) (by decide)).2.2.2.1 x z)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 3 4 8 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 3 4 8 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun nx y nz ↦ (ord 2 3 5 6 (by decide) (by decide) (by decide)).1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 2 3 5 6 (by decide) (by decide) (by decide)).2.1.1 x z)
  · exact fun nx y nz ↦ (ord 2 3 5 6 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 2 3 5 6 (by decide) (by decide) (by decide)).2.2.1.1 x z)
  · exact fun nx y nz ↦ (ord 2 3 5 6 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun nx y nz ↦ (ord 2 3 5 6 (by decide) (by decide) (by decide)).2.2.2.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 3 5 6 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 3 5 6 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 3 5 6 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 3 5 6 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun x ny z ↦ ny ((ord 2 3 5 7 (by decide) (by decide) (by decide)).1.1 x z)
  · exact fun nx y nz ↦ (ord 2 3 5 7 (by decide) (by decide) (by decide)).1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 2 3 5 7 (by decide) (by decide) (by decide)).2.1.1 x z)
  · exact fun nx y nz ↦ (ord 2 3 5 7 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 2 3 5 7 (by decide) (by decide) (by decide)).2.2.1.1 x z)
  · exact fun nx y nz ↦ (ord 2 3 5 7 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun nx y nz ↦ (ord 2 3 5 7 (by decide) (by decide) (by decide)).2.2.2.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 3 5 7 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 3 5 7 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 3 5 7 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 3 5 7 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun x ny z ↦ ny ((ord 2 3 5 8 (by decide) (by decide) (by decide)).2.1.1 x z)
  · exact fun nx y nz ↦ (ord 2 3 5 8 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 2 3 5 8 (by decide) (by decide) (by decide)).2.2.1.1 x z)
  · exact fun nx y nz ↦ (ord 2 3 5 8 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 3 5 8 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 3 5 8 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun nx y nz ↦ (ord 2 3 6 7 (by decide) (by decide) (by decide)).1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 2 3 6 7 (by decide) (by decide) (by decide)).2.1.1 x z)
  · exact fun nx y nz ↦ (ord 2 3 6 7 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 2 3 6 7 (by decide) (by decide) (by decide)).2.2.1.1 x z)
  · exact fun nx y nz ↦ (ord 2 3 6 7 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun nx y nz ↦ (ord 2 3 6 7 (by decide) (by decide) (by decide)).2.2.2.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 3 6 7 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 3 6 7 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 3 6 7 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 3 6 7 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun x ny z ↦ ny ((ord 2 3 6 8 (by decide) (by decide) (by decide)).1.1 x z)
  · exact fun nx y nz ↦ (ord 2 3 6 8 (by decide) (by decide) (by decide)).1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 2 3 6 8 (by decide) (by decide) (by decide)).2.1.1 x z)
  · exact fun nx y nz ↦ (ord 2 3 6 8 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 2 3 6 8 (by decide) (by decide) (by decide)).2.2.1.1 x z)
  · exact fun nx y nz ↦ (ord 2 3 6 8 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun nx y nz ↦ (ord 2 3 6 8 (by decide) (by decide) (by decide)).2.2.2.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 3 6 8 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 3 6 8 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun nx y nz ↦ (ord 2 3 7 8 (by decide) (by decide) (by decide)).1.2 nx nz y
  · exact fun nx y nz ↦ (ord 2 3 7 8 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun nx y nz ↦ (ord 2 3 7 8 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun nx y nz ↦ (ord 2 3 7 8 (by decide) (by decide) (by decide)).2.2.2.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 3 7 8 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun nx y nz ↦ (ord 2 4 5 6 (by decide) (by decide) (by decide)).1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 2 4 5 6 (by decide) (by decide) (by decide)).2.1.1 x z)
  · exact fun nx y nz ↦ (ord 2 4 5 6 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 2 4 5 6 (by decide) (by decide) (by decide)).2.2.1.1 x z)
  · exact fun nx y nz ↦ (ord 2 4 5 6 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 2 4 5 6 (by decide) (by decide) (by decide)).2.2.2.1 x z)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 4 5 6 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 4 5 6 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 4 5 6 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 4 5 6 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun x ny z ↦ ny ((ord 2 4 5 7 (by decide) (by decide) (by decide)).2.1.1 x z)
  · exact fun nx y nz ↦ (ord 2 4 5 7 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 2 4 5 7 (by decide) (by decide) (by decide)).2.2.1.1 x z)
  · exact fun nx y nz ↦ (ord 2 4 5 7 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 2 4 5 7 (by decide) (by decide) (by decide)).2.2.2.1 x z)
  · exact fun nx y nz ↦ (ord 2 4 5 7 (by decide) (by decide) (by decide)).2.2.2.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 4 5 7 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 4 5 7 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 4 5 7 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 4 5 8 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun nx y nz ↦ (ord 2 4 6 7 (by decide) (by decide) (by decide)).1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 2 4 6 7 (by decide) (by decide) (by decide)).2.1.1 x z)
  · exact fun nx y nz ↦ (ord 2 4 6 7 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 2 4 6 7 (by decide) (by decide) (by decide)).2.2.1.1 x z)
  · exact fun nx y nz ↦ (ord 2 4 6 7 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 2 4 6 7 (by decide) (by decide) (by decide)).2.2.2.1 x z)
  · exact fun nx y nz ↦ (ord 2 4 6 7 (by decide) (by decide) (by decide)).2.2.2.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 4 6 7 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 4 6 7 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 4 6 7 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun nx y nz ↦ (ord 2 4 6 8 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 2 4 6 8 (by decide) (by decide) (by decide)).2.2.1.1 x z)
  · exact fun nx y nz ↦ (ord 2 4 6 8 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 4 6 8 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun nx y nz ↦ (ord 2 4 7 8 (by decide) (by decide) (by decide)).1.2 nx nz y
  · exact fun nx y nz ↦ (ord 2 4 7 8 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun nx y nz ↦ (ord 2 4 7 8 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 4 7 8 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun nx y nz ↦ (ord 2 5 6 7 (by decide) (by decide) (by decide)).1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 2 5 6 7 (by decide) (by decide) (by decide)).2.1.1 x z)
  · exact fun nx y nz ↦ (ord 2 5 6 7 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 2 5 6 7 (by decide) (by decide) (by decide)).2.2.1.1 x z)
  · exact fun nx y nz ↦ (ord 2 5 6 7 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 2 5 6 7 (by decide) (by decide) (by decide)).2.2.2.1 x z)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 5 6 7 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 5 6 7 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 5 6 7 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 5 6 7 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun nx y nz ↦ (ord 2 5 6 8 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun nx y nz ↦ (ord 2 5 6 8 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 5 6 8 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun nx y nz ↦ (ord 2 5 7 8 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun nx y nz ↦ (ord 2 5 7 8 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 5 7 8 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun x ny z ↦ ny ((ord 2 6 7 8 (by decide) (by decide) (by decide)).2.1.1 x z)
  · exact fun nx y nz ↦ (ord 2 6 7 8 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 2 6 7 8 (by decide) (by decide) (by decide)).2.2.1.1 x z)
  · exact fun nx y nz ↦ (ord 2 6 7 8 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun nx y nz ↦ (ord 2 6 7 8 (by decide) (by decide) (by decide)).2.2.2.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 6 7 8 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 2 6 7 8 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun x ny z ↦ ny ((ord 3 4 5 6 (by decide) (by decide) (by decide)).1.1 x z)
  · exact fun nx y nz ↦ (ord 3 4 5 6 (by decide) (by decide) (by decide)).1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 3 4 5 6 (by decide) (by decide) (by decide)).2.1.1 x z)
  · exact fun nx y nz ↦ (ord 3 4 5 6 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 3 4 5 6 (by decide) (by decide) (by decide)).2.2.1.1 x z)
  · exact fun nx y nz ↦ (ord 3 4 5 6 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 3 4 5 6 (by decide) (by decide) (by decide)).2.2.2.1 x z)
  · exact fun nx y nz ↦ (ord 3 4 5 6 (by decide) (by decide) (by decide)).2.2.2.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 3 4 5 6 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 3 4 5 6 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 3 4 5 6 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 3 4 5 6 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun x ny z ↦ ny ((ord 3 4 5 7 (by decide) (by decide) (by decide)).1.1 x z)
  · exact fun nx y nz ↦ (ord 3 4 5 7 (by decide) (by decide) (by decide)).1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 3 4 5 7 (by decide) (by decide) (by decide)).2.1.1 x z)
  · exact fun nx y nz ↦ (ord 3 4 5 7 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 3 4 5 7 (by decide) (by decide) (by decide)).2.2.1.1 x z)
  · exact fun nx y nz ↦ (ord 3 4 5 7 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 3 4 5 7 (by decide) (by decide) (by decide)).2.2.2.1 x z)
  · exact fun nx y nz ↦ (ord 3 4 5 7 (by decide) (by decide) (by decide)).2.2.2.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 3 4 5 7 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 3 4 5 7 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 3 4 5 7 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 3 4 5 7 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun nx y nz ↦ (ord 3 4 5 8 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun nx y nz ↦ (ord 3 4 5 8 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun nx y nz ↦ (ord 3 4 5 8 (by decide) (by decide) (by decide)).2.2.2.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 3 4 5 8 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 3 4 5 8 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 3 4 5 8 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun x ny z ↦ ny ((ord 3 4 6 7 (by decide) (by decide) (by decide)).1.1 x z)
  · exact fun nx y nz ↦ (ord 3 4 6 7 (by decide) (by decide) (by decide)).1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 3 4 6 7 (by decide) (by decide) (by decide)).2.1.1 x z)
  · exact fun x ny z ↦ ny ((ord 3 4 6 7 (by decide) (by decide) (by decide)).2.2.1.1 x z)
  · exact fun nx y nz ↦ (ord 3 4 6 7 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 3 4 6 7 (by decide) (by decide) (by decide)).2.2.2.1 x z)
  · exact fun nx y nz ↦ (ord 3 4 6 7 (by decide) (by decide) (by decide)).2.2.2.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 3 4 6 7 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 3 4 6 7 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 3 4 6 7 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 3 4 6 7 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun x ny z ↦ ny ((ord 3 4 6 8 (by decide) (by decide) (by decide)).1.1 x z)
  · exact fun nx y nz ↦ (ord 3 4 6 8 (by decide) (by decide) (by decide)).1.2 nx nz y
  · exact fun nx y nz ↦ (ord 3 4 6 8 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 3 4 6 8 (by decide) (by decide) (by decide)).2.2.1.1 x z)
  · exact fun nx y nz ↦ (ord 3 4 6 8 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 3 4 6 8 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 3 4 6 8 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 3 4 6 8 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun nx y nz ↦ (ord 3 4 7 8 (by decide) (by decide) (by decide)).1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 3 4 7 8 (by decide) (by decide) (by decide)).2.1.1 x z)
  · exact fun nx y nz ↦ (ord 3 4 7 8 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 3 4 7 8 (by decide) (by decide) (by decide)).2.2.1.1 x z)
  · exact fun nx y nz ↦ (ord 3 4 7 8 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 3 4 7 8 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 3 4 7 8 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 3 4 7 8 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 3 4 7 8 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun x ny z ↦ ny ((ord 3 5 6 7 (by decide) (by decide) (by decide)).1.1 x z)
  · exact fun nx y nz ↦ (ord 3 5 6 7 (by decide) (by decide) (by decide)).1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 3 5 6 7 (by decide) (by decide) (by decide)).2.1.1 x z)
  · exact fun nx y nz ↦ (ord 3 5 6 7 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 3 5 6 7 (by decide) (by decide) (by decide)).2.2.1.1 x z)
  · exact fun nx y nz ↦ (ord 3 5 6 7 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 3 5 6 7 (by decide) (by decide) (by decide)).2.2.2.1 x z)
  · exact fun nx y nz ↦ (ord 3 5 6 7 (by decide) (by decide) (by decide)).2.2.2.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 3 5 6 7 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 3 5 6 7 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 3 5 6 7 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 3 5 6 7 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun x ny z ↦ ny ((ord 3 5 6 8 (by decide) (by decide) (by decide)).1.1 x z)
  · exact fun nx y nz ↦ (ord 3 5 6 8 (by decide) (by decide) (by decide)).1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 3 5 6 8 (by decide) (by decide) (by decide)).2.2.1.1 x z)
  · exact fun nx y nz ↦ (ord 3 5 6 8 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 3 5 6 8 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 3 5 6 8 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 3 5 6 8 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 3 5 6 8 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun x ny z ↦ ny ((ord 3 5 7 8 (by decide) (by decide) (by decide)).1.1 x z)
  · exact fun x ny z ↦ ny ((ord 3 5 7 8 (by decide) (by decide) (by decide)).2.1.1 x z)
  · exact fun nx y nz ↦ (ord 3 5 7 8 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 3 5 7 8 (by decide) (by decide) (by decide)).2.2.1.1 x z)
  · exact fun nx y nz ↦ (ord 3 5 7 8 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 3 5 7 8 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 3 5 7 8 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 3 5 7 8 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 3 5 7 8 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun nx y nz ↦ (ord 3 6 7 8 (by decide) (by decide) (by decide)).1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 3 6 7 8 (by decide) (by decide) (by decide)).2.1.1 x z)
  · exact fun nx y nz ↦ (ord 3 6 7 8 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 3 6 7 8 (by decide) (by decide) (by decide)).2.2.1.1 x z)
  · exact fun nx y nz ↦ (ord 3 6 7 8 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun nx y nz ↦ (ord 3 6 7 8 (by decide) (by decide) (by decide)).2.2.2.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 3 6 7 8 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 3 6 7 8 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 3 6 7 8 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 3 6 7 8 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun x ny z ↦ ny ((ord 4 5 6 7 (by decide) (by decide) (by decide)).1.1 x z)
  · exact fun nx y nz ↦ (ord 4 5 6 7 (by decide) (by decide) (by decide)).1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 4 5 6 7 (by decide) (by decide) (by decide)).2.1.1 x z)
  · exact fun nx y nz ↦ (ord 4 5 6 7 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 4 5 6 7 (by decide) (by decide) (by decide)).2.2.1.1 x z)
  · exact fun nx y nz ↦ (ord 4 5 6 7 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 4 5 6 7 (by decide) (by decide) (by decide)).2.2.2.1 x z)
  · exact fun nx y nz ↦ (ord 4 5 6 7 (by decide) (by decide) (by decide)).2.2.2.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 4 5 6 7 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 4 5 6 7 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 4 5 6 7 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 4 5 6 7 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun x ny z ↦ ny ((ord 4 5 6 8 (by decide) (by decide) (by decide)).1.1 x z)
  · exact fun nx y nz ↦ (ord 4 5 6 8 (by decide) (by decide) (by decide)).1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 4 5 6 8 (by decide) (by decide) (by decide)).2.1.1 x z)
  · exact fun nx y nz ↦ (ord 4 5 6 8 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 4 5 6 8 (by decide) (by decide) (by decide)).2.2.1.1 x z)
  · exact fun nx y nz ↦ (ord 4 5 6 8 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 4 5 6 8 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 4 5 6 8 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 4 5 6 8 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 4 5 6 8 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun x ny z ↦ ny ((ord 4 5 7 8 (by decide) (by decide) (by decide)).1.1 x z)
  · exact fun nx y nz ↦ (ord 4 5 7 8 (by decide) (by decide) (by decide)).1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 4 5 7 8 (by decide) (by decide) (by decide)).2.1.1 x z)
  · exact fun x ny z ↦ ny ((ord 4 5 7 8 (by decide) (by decide) (by decide)).2.2.1.1 x z)
  · exact fun nx y nz ↦ (ord 4 5 7 8 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 4 5 7 8 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 4 5 7 8 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 4 5 7 8 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 4 5 7 8 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun x ny z ↦ ny ((ord 4 6 7 8 (by decide) (by decide) (by decide)).2.1.1 x z)
  · exact fun nx y nz ↦ (ord 4 6 7 8 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 4 6 7 8 (by decide) (by decide) (by decide)).2.2.1.1 x z)
  · exact fun nx y nz ↦ (ord 4 6 7 8 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 4 6 7 8 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 4 6 7 8 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 4 6 7 8 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 4 6 7 8 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun x ny z ↦ ny ((ord 5 6 7 8 (by decide) (by decide) (by decide)).1.1 x z)
  · exact fun nx y nz ↦ (ord 5 6 7 8 (by decide) (by decide) (by decide)).1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 5 6 7 8 (by decide) (by decide) (by decide)).2.1.1 x z)
  · exact fun nx y nz ↦ (ord 5 6 7 8 (by decide) (by decide) (by decide)).2.1.2 nx nz y
  · exact fun x ny z ↦ ny ((ord 5 6 7 8 (by decide) (by decide) (by decide)).2.2.1.1 x z)
  · exact fun nx y nz ↦ (ord 5 6 7 8 (by decide) (by decide) (by decide)).2.2.1.2 nx nz y
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 5 6 7 8 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 5 6 7 8 from ⟨⟨fun x ↦ (h1 x).elim,fun x ↦ (h2 x).elim⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 5 6 7 8 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun x ↦ (h3 x).elim,fun x ↦ (h4 x).elim⟩⟩)
  · exact fun h1 h2 h3 h4 nq ↦ nq (show Quartet o 5 6 7 8 from ⟨⟨fun _ ↦ h2,fun _ ↦ h1⟩,⟨fun _ ↦ h4,fun _ ↦ h3⟩⟩)
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨0,1,2,3,4,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨0,1,2,3,5,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨0,1,2,3,6,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨0,1,2,4,5,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨0,1,2,4,6,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨0,1,2,5,6,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨0,1,2,5,7,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨0,1,2,6,7,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨0,1,2,6,8,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨0,1,3,4,5,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨0,1,3,4,6,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨0,1,3,5,6,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨0,2,3,4,5,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨0,2,3,4,6,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨0,2,3,4,7,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨0,2,3,4,8,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨0,2,3,5,6,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨0,2,3,5,7,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨0,2,3,5,8,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨0,2,3,6,7,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨0,2,3,6,8,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨0,2,4,5,6,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨0,2,4,5,7,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨0,2,4,6,7,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨0,2,5,6,7,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨0,2,6,7,8,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨0,3,4,5,6,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨0,3,4,5,7,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨0,3,4,6,7,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨0,3,4,6,8,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨0,3,4,7,8,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨0,3,5,6,7,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨0,3,5,6,8,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨0,3,5,7,8,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨0,3,6,7,8,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨0,4,5,6,7,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨0,4,5,6,8,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨0,4,5,7,8,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨0,4,6,7,8,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨0,5,6,7,8,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨1,2,3,4,5,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨1,2,3,4,6,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨1,2,3,4,7,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨1,2,3,4,8,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨1,2,3,5,6,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨1,2,3,5,7,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨1,2,3,5,8,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨1,2,3,6,7,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨1,2,3,6,8,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨1,2,3,7,8,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨1,2,4,5,6,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨1,2,4,5,7,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨1,2,4,7,8,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨1,2,5,7,8,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨1,2,6,7,8,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨1,3,4,5,8,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨1,3,5,6,7,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨1,3,5,7,8,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨1,3,6,7,8,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨1,4,5,6,7,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨1,4,6,7,8,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨1,5,6,7,8,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨2,3,4,5,6,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨2,3,4,5,7,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨2,3,4,6,7,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨2,3,4,6,8,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨2,3,4,7,8,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨2,3,5,6,7,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨2,3,5,7,8,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨2,3,6,7,8,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨2,4,5,6,7,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨2,4,5,6,8,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨2,4,6,7,8,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨2,5,6,7,8,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨3,4,5,6,7,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨3,4,5,7,8,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨3,4,6,7,8,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨3,5,6,7,8,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun q1 q2 q3 q4 q5 ↦ no ⟨4,5,6,7,8,by decide,by decide,by decide,by decide,q1,q2,q3,q4,q5⟩
  · exact fun neg ↦ neg (pivot 1 2 (by decide) (by decide))
  · exact fun neg ↦ neg (pivot 1 3 (by decide) (by decide))
  · exact fun neg ↦ neg (pivot 1 4 (by decide) (by decide))
  · exact fun neg ↦ neg (pivot 1 5 (by decide) (by decide))
  · exact fun neg ↦ neg (pivot 1 6 (by decide) (by decide))
  · exact fun neg ↦ neg (pivot 1 7 (by decide) (by decide))
  · exact fun neg ↦ neg (pivot 1 8 (by decide) (by decide))
  · exact fun neg ↦ neg (pivot 2 3 (by decide) (by decide))
  · exact fun neg ↦ neg (pivot 2 4 (by decide) (by decide))
  · exact fun neg ↦ neg (pivot 2 5 (by decide) (by decide))
  · exact fun neg ↦ neg (pivot 2 6 (by decide) (by decide))
  · exact fun neg ↦ neg (pivot 2 7 (by decide) (by decide))
  · exact fun neg ↦ neg (pivot 2 8 (by decide) (by decide))
  · exact fun neg ↦ neg (pivot 3 4 (by decide) (by decide))
  · exact fun neg ↦ neg (pivot 3 5 (by decide) (by decide))
  · exact fun neg ↦ neg (pivot 3 6 (by decide) (by decide))
  · exact fun neg ↦ neg (pivot 3 7 (by decide) (by decide))
  · exact fun neg ↦ neg (pivot 3 8 (by decide) (by decide))
  · exact fun neg ↦ neg (pivot 4 5 (by decide) (by decide))
  · exact fun neg ↦ neg (pivot 4 6 (by decide) (by decide))
  · exact fun neg ↦ neg (pivot 4 7 (by decide) (by decide))
  · exact fun neg ↦ neg (pivot 4 8 (by decide) (by decide))
  · exact fun neg ↦ neg (pivot 5 6 (by decide) (by decide))
  · exact fun neg ↦ neg (pivot 5 7 (by decide) (by decide))
  · exact fun neg ↦ neg (pivot 5 8 (by decide) (by decide))
  · exact fun neg ↦ neg (pivot 6 7 (by decide) (by decide))
  · exact fun neg ↦ neg (pivot 6 8 (by decide) (by decide))
  · exact fun neg ↦ neg (pivot 7 8 (by decide) (by decide))

end NinePointOrder

namespace PlanarOrder
abbrev Plane := EuclideanSpace ℝ (Fin 2)
def area (a b c : Plane) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

def BetweenSigns (a b c : ℝ) : Prop :=
  (0 < a → 0 < c → 0 < b) ∧ (a < 0 → c < 0 → b < 0)

private theorem between_of_linear {a b c u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (eq : u*b = v*a + w*c) :
    BetweenSigns a b c := by
  constructor
  · intro ha hc
    exact pos_of_mul_pos_right (eq.symm ▸ add_pos (mul_pos hv ha) (mul_pos hw hc)) hu.le
  · intro ha hc
    exact neg_of_mul_neg_right (eq.symm ▸ add_neg (mul_neg_of_pos_of_neg hv ha) (mul_neg_of_pos_of_neg hw hc)) hu.le

/-- In increasing first-coordinate order, the four signs of the ordered
triangles change at most once. Each middle determinant is a positive
linear combination of either pair of surrounding determinants. -/
theorem four_signs {a b c d : Plane} (ab : a 0 < b 0) (bc : b 0 < c 0) (cd : c 0 < d 0) :
    let A := area a b c
    let B := area a b d
    let C := area a c d
    let D := area b c d
    BetweenSigns A B C ∧ BetweenSigns A B D ∧ BetweenSigns A C D ∧ BetweenSigns B C D := by
  dsimp only
  refine ⟨between_of_linear (sub_pos.mpr (ab.trans bc)) (sub_pos.mpr ((ab.trans bc).trans cd)) (sub_pos.mpr ab) ?_,
    between_of_linear (sub_pos.mpr bc) (sub_pos.mpr (bc.trans cd)) (sub_pos.mpr ab) ?_,
    between_of_linear (sub_pos.mpr bc) (sub_pos.mpr cd) (sub_pos.mpr (ab.trans bc)) ?_,
    between_of_linear (sub_pos.mpr (bc.trans cd)) (sub_pos.mpr cd) (sub_pos.mpr ((ab.trans bc).trans cd)) ?_⟩
  all_goals unfold area; ring

open OMA.S_opg_erdos_szekeres_conjecture

def coord (t : ℝ) (p : Plane) : ℝ := p 0+t*p 1

theorem generic_coord (S : Finset Plane) : ∃ t : ℝ, Set.InjOn (coord t) S := by
  classical
  let bad := (S ×ˢ S).image (fun xy ↦ (xy.2 0 - xy.1 0) / (xy.1 1 - xy.2 1))
  obtain ⟨t,ht⟩ := bad.exists_notMem
  refine ⟨t,?_⟩
  intro a ha b hb eq
  change a 0+t*a 1=b 0+t*b 1 at eq
  by_cases h : a 1=b 1
  · ext i
    fin_cases i
    · change a 0=b 0
      rw [h] at eq; linarith
    · exact h
  · exfalso
    apply ht
    apply Finset.mem_image.mpr
    refine ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,?_⟩
    exact (div_eq_iff (sub_ne_zero.mpr h)).mpr (by linarith only [eq])

noncomputable def angular (t : ℝ) (p a : Plane) : ℝ := (a 1-p 1)/(coord t a - coord t p)
noncomputable def chart (t : ℝ) (p a : Plane) : Plane :=
  WithLp.toLp 2 ![angular t p a,1/(coord t a-coord t p)]

theorem base_area {t : ℝ} {p a b : Plane} (ha : 0 < coord t a-coord t p)
    (hb : 0 < coord t b-coord t p) :
    area p a b = (angular t p b-angular t p a)*(coord t a-coord t p)*(coord t b-coord t p) := by
  unfold angular
  field_simp [ha.ne',hb.ne']
  unfold area coord
  ring

theorem chart_area {t : ℝ} {p a b c : Plane}
    (ha : 0 < coord t a-coord t p) (hb : 0 < coord t b-coord t p) (hc : 0 < coord t c-coord t p) :
    area (chart t p a) (chart t p b) (chart t p c) =
      area a b c / ((coord t a-coord t p)*(coord t b-coord t p)*(coord t c-coord t p)) := by
  unfold area
  change (angular t p b-angular t p a)*(1/(coord t c-coord t p)-1/(coord t a-coord t p)) -
    (1/(coord t b-coord t p)-1/(coord t a-coord t p))*(angular t p c-angular t p a) = _
  unfold angular
  field_simp [ha.ne',hb.ne',hc.ne']
  unfold coord
  ring

theorem radial_enumeration (S : Finset Plane) (gp : IsGeneralPosition S) (card : S.card = 9) :
    ∃ (p : Plane) (t : ℝ) (u : Fin 8 → Plane), p ∈ S ∧ (∀ i, u i ∈ S ∧ u i ≠ p) ∧
      (∀ i, 0 < coord t (u i)-coord t p) ∧ StrictMono (fun i ↦ angular t p (u i)) := by
  classical
  obtain ⟨t,hinj⟩ := generic_coord S
  obtain ⟨p,hp,min⟩ := S.exists_min_image (coord t) (Finset.card_pos.mp (by omega))
  let A := S.erase p
  have base {a : Plane} (ha : a ∈ A) : 0 < coord t a-coord t p :=
    sub_pos.mpr ((min a (Finset.mem_of_mem_erase ha)).lt_of_ne (fun he ↦
      (Finset.ne_of_mem_erase ha) (hinj hp (Finset.mem_of_mem_erase ha) he).symm))
  have inj : Set.InjOn (angular t p) A := by
    intro a ha b hb he
    by_contra ne
    have noncol := gp p hp a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
      (Finset.ne_of_mem_erase ha).symm ne (Finset.ne_of_mem_erase hb).symm
    have nz := OMA.R_opg_erdos_szekeres_conjecture_R2.orient_ne (orient := area)
      (fun _ _ _ ↦ rfl) (Finset.ne_of_mem_erase ha).symm noncol
    rw [base_area (base ha) (base hb),he,sub_self,zero_mul,zero_mul] at nz
    exact nz rfl
  let K := A.image (angular t p)
  have hK : K.card = 8 := by
    rw [show K.card = A.card from Finset.card_image_of_injOn inj]
    simp [A,Finset.card_erase_of_mem hp,card]
  let e := K.orderEmbOfFin hK
  have pick (i : Fin 8) : ∃ x ∈ A, angular t p x = e i :=
    Finset.mem_image.mp (K.orderEmbOfFin_mem hK i)
  choose u hu val using pick
  refine ⟨p,t,u,hp,fun i ↦ ⟨Finset.mem_of_mem_erase (hu i),Finset.ne_of_mem_erase (hu i)⟩,
    fun i ↦ base (hu i),?_⟩
  intro i j ij
  change angular t p (u i) < angular t p (u j)
  rw [val i,val j]
  exact e.strictMono ij

private theorem signs_iff {a b c x y z : ℝ} (h : BetweenSigns a b c) (ha : a ≠ 0) (hc : c ≠ 0)
    (ax : (0 < a) ↔ (0 < x)) (by' : (0 < b) ↔ (0 < y)) (cz : (0 < c) ↔ (0 < z)) :
    NinePointOrder.Between (0 < x) (0 < y) (0 < z) := by
  constructor
  · exact fun hx hz ↦ by'.mp (h.1 (ax.mpr hx) (cz.mpr hz))
  · intro hx hz hy
    have a' : a < 0 := lt_of_le_of_ne (le_of_not_gt (fun pos ↦ hx (ax.mp pos))) ha
    have c' : c < 0 := lt_of_le_of_ne (le_of_not_gt (fun pos ↦ hz (cz.mp pos))) hc
    exact (h.2 a' c').not_gt (by'.mpr hy)

def Ordered (o : Fin 9 → Fin 9 → Fin 9 → Prop) : Prop :=
  ∀ a b c d : Fin 9, a < b → b < c → c < d →
    let A := o a b c
    let B := o a b d
    let C := o a c d
    let D := o b c d
    NinePointOrder.Between A B C ∧ NinePointOrder.Between A B D ∧
      NinePointOrder.Between A C D ∧ NinePointOrder.Between B C D

theorem ordered_points (S : Finset Plane) (gp : IsGeneralPosition S) (card : S.card=9) :
    ∃ v : Fin 9 → Plane, Function.Injective v ∧ (∀ i, v i ∈ S) ∧
      let o := fun i j k ↦ 0 < area (v i) (v j) (v k)
      Ordered o ∧ ∀ i j : Fin 9, 0 < i → i < j → o 0 i j := by
  obtain ⟨p,t,u,hp,mem,base,mono⟩ := radial_enumeration S gp card
  let v : Fin 9 → Plane := Fin.cases p u
  have distinct : Function.Injective u := fun i j eq ↦ mono.injective (congrArg (angular t p) eq)
  have inj : Function.Injective v := by
    intro i j eq
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · exact False.elim ((mem _).2 eq.symm)
    · exact False.elim ((mem _).2 eq)
    · exact congrArg Fin.succ (distinct eq)
  have incl (i : Fin 9) : v i ∈ S := by
    cases i using Fin.cases with
    | zero => exact hp
    | succ j => exact (mem j).1
  let o := fun i j k ↦ 0 < area (v i) (v j) (v k)
  have pivot (i j : Fin 9) (ip : 0 < i) (ij : i < j) : o 0 i j := by
    obtain ⟨b,rfl⟩ := Fin.exists_succ_eq_of_ne_zero ip.ne'
    obtain ⟨c,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (ip.trans ij).ne'
    change 0 < area p (u b) (u c)
    rw [base_area (base b) (base c)]
    exact mul_pos (mul_pos (sub_pos.mpr (mono (Fin.succ_lt_succ_iff.mp ij))) (base b)) (base c)
  refine ⟨v,inj,incl,?_,pivot⟩
  intro i j k l ij jk kl
  by_cases zero : i=0
  · subst i
    have A := pivot j k ij jk
    have B := pivot j l ij (jk.trans kl)
    have C := pivot k l (ij.trans jk) kl
    have good {x y z : Prop} (hx : x) (hy : y) : NinePointOrder.Between x y z :=
      ⟨fun _ _ ↦ hy,fun n _ ↦ False.elim (n hx)⟩
    exact ⟨good A B,good A B,good A C,good B C⟩
  · obtain ⟨a,rfl⟩ := Fin.exists_succ_eq_of_ne_zero zero
    obtain ⟨b,rfl⟩ := Fin.exists_succ_eq_of_ne_zero ((Fin.zero_le _).trans_lt ij).ne'
    obtain ⟨c,rfl⟩ := Fin.exists_succ_eq_of_ne_zero ((Fin.zero_le _).trans_lt jk).ne'
    obtain ⟨d,rfl⟩ := Fin.exists_succ_eq_of_ne_zero ((Fin.zero_le _).trans_lt kl).ne'
    let z := fun i ↦ chart t p (u i)
    have strict : StrictMono (fun i ↦ z i 0) := mono
    have chart_sign (x y w : Fin 8) : 0 < area (z x) (z y) (z w) ↔ 0 < area (u x) (u y) (u w) := by
      change 0 < area (chart t p (u x)) (chart t p (u y)) (chart t p (u w)) ↔ _
      rw [chart_area (base x) (base y) (base w)]
      exact div_pos_iff_of_pos_right (mul_pos (mul_pos (base x) (base y)) (base w))
    have nz {x y w : Fin 8} (xy : x < y) (yw : y < w) : area (z x) (z y) (z w) ≠ 0 := by
      rw [show area (z x) (z y) (z w) = _ from chart_area (base x) (base y) (base w)]
      refine div_ne_zero ?_ (mul_ne_zero (mul_ne_zero (base x).ne' (base y).ne') (base w).ne')
      exact OMA.R_opg_erdos_szekeres_conjecture_R2.orient_ne (orient := area) (fun _ _ _ ↦ rfl)
        (distinct.ne xy.ne) (gp _ (mem x).1 _ (mem y).1 _ (mem w).1
          (distinct.ne xy.ne) (distinct.ne yw.ne) (distinct.ne (xy.trans yw).ne))
    have ab := Fin.succ_lt_succ_iff.mp ij
    have bc := Fin.succ_lt_succ_iff.mp jk
    have cd := Fin.succ_lt_succ_iff.mp kl
    obtain ⟨A,B,C,D⟩ := four_signs (strict ab) (strict bc) (strict cd)
    exact ⟨signs_iff A (nz ab bc) (nz (ab.trans bc) cd) (chart_sign ..) (chart_sign ..) (chart_sign ..),
      signs_iff B (nz ab bc) (nz bc cd) (chart_sign ..) (chart_sign ..) (chart_sign ..),
      signs_iff C (nz ab bc) (nz bc cd) (chart_sign ..) (chart_sign ..) (chart_sign ..),
      signs_iff D (nz ab (bc.trans cd)) (nz bc cd) (chart_sign ..) (chart_sign ..) (chart_sign ..)⟩

private theorem pair_pos {x y : ℝ} (nx : x ≠ 0) (ny : y ≠ 0) (h : (0 < x) ↔ (0 < y)) : 0 < x*y := by
  by_cases pos : 0 < x
  · exact mul_pos pos (h.mp pos)
  · exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (le_of_not_gt pos) nx)
      (lt_of_le_of_ne (le_of_not_gt (fun hy ↦ pos (h.mpr hy))) ny)

theorem five_of_nine
    (finite : ∀ o : Fin 9 → Fin 9 → Fin 9 → Prop, Ordered o →
      (∀ i j : Fin 9, 0 < i → i < j → o 0 i j) →
      ∃ a b c d e : Fin 9, a < b ∧ b < c ∧ c < d ∧ d < e ∧
        NinePointOrder.Quartet o a b c d ∧ NinePointOrder.Quartet o a b c e ∧
        NinePointOrder.Quartet o a b d e ∧ NinePointOrder.Quartet o a c d e ∧
        NinePointOrder.Quartet o b c d e)
    (S : Finset Plane) (gp : IsGeneralPosition S) (card : 9 ≤ S.card) :
    ∃ T ⊆ S, T.card=5 ∧ InConvexPosition T := by
  classical
  obtain ⟨B,subB,hB⟩ := Finset.exists_subset_card_eq card
  have gpB : IsGeneralPosition B := fun a ha b hb c hc ↦ gp a (subB ha) b (subB hb) c (subB hc)
  obtain ⟨v,inj,mem,ordered,pivot⟩ := ordered_points B gpB hB
  let o := fun i j k ↦ 0 < area (v i) (v j) (v k)
  obtain ⟨a,b,c,d,e,ab,bc,cd,de,Q1,Q2,Q3,Q4,Q5⟩ := finite o ordered pivot
  have nz {i j k : Fin 9} (ij : i < j) (jk : j < k) : area (v i) (v j) (v k) ≠ 0 :=
    OMA.R_opg_erdos_szekeres_conjecture_R2.orient_ne (orient := area) (fun _ _ _ ↦ rfl)
      (inj.ne ij.ne) (gpB _ (mem i) _ (mem j) _ (mem k) (inj.ne ij.ne) (inj.ne jk.ne) (inj.ne (ij.trans jk).ne))
  have four {i j k l : Fin 9} (ij : i < j) (jk : j < k) (kl : k < l)
      (hq : NinePointOrder.Quartet o i j k l) : InConvexPosition (({i,j,k,l} : Finset _).image v) := by
    let q := fun x y z w ↦ area x y z * area x y w * area x z w * area y z w
    have pos : 0 < q (v i) (v j) (v k) (v l) := by
      simpa only [q,mul_assoc] using mul_pos (pair_pos (nz ij jk) (nz ij (jk.trans kl)) hq.1)
        (pair_pos (nz (ij.trans jk) kl) (nz jk kl) hq.2)
    simp only [Finset.image_insert,Finset.image_singleton]
    exact OMA.R_opg_erdos_szekeres_conjecture_R2.convex_four (orient := area) (quad := q)
      (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) pos
  let I : Finset (Fin 9) := {a,b,c,d,e}
  have ac := ab.trans bc
  have ad := ac.trans cd
  have ae := ad.trans de
  have bd := bc.trans cd
  have be := bd.trans de
  have ce := cd.trans de
  have count : I.card = 5 := by simp [I,Finset.card_insert_of_notMem,ab.ne,bc.ne,cd.ne,de.ne,
    ac.ne,ad.ne,ae.ne,bd.ne,be.ne,ce.ne]
  have countV : (I.image v).card = 5 := (Finset.card_image_of_injective _ inj).trans count
  refine ⟨I.image v,?_,countV,OMA.R_opg_erdos_szekeres_conjecture_R2.convex_of_four _ (by omega) ?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact subB (mem i)
  intro U hU h4
  obtain ⟨J,hJ,rfl⟩ := Finset.subset_image_iff.mp hU
  have cardJ : J.card=4 := (Finset.card_image_of_injective _ inj).symm.trans h4
  have missing : (I \ J).card=1 := by rw [Finset.card_sdiff_of_subset hJ,count,cardJ]
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp missing
  have memX : x ∈ I \ J := by rw [hx]; simp
  have inI := (Finset.mem_sdiff.mp memX).1
  have J_eq : J = I.erase x := by
    ext y
    constructor
    · intro hy
      exact Finset.mem_erase.mpr ⟨fun eq ↦ (Finset.mem_sdiff.mp memX).2 (eq ▸ hy),hJ hy⟩
    · intro hy
      obtain ⟨ne,hi⟩ := Finset.mem_erase.mp hy
      by_contra bad
      have h : y ∈ I \ J := Finset.mem_sdiff.mpr ⟨hi,bad⟩
      exact ne (Finset.mem_singleton.mp (hx ▸ h))
  rw [J_eq]
  simp only [I,Finset.mem_insert,Finset.mem_singleton] at inI
  rcases inI with hx|hx|hx|hx|hx <;> subst x
  · have cut : I.erase a = {b,c,d,e} := by
      ext y
      simp only [I,Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
      grind
    rw [cut]
    exact four bc cd de Q5
  · have cut : I.erase b = {a,c,d,e} := by
      ext y
      simp only [I,Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
      grind
    rw [cut]
    exact four ac cd de Q4
  · have cut : I.erase c = {a,b,d,e} := by
      ext y
      simp only [I,Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
      grind
    rw [cut]
    exact four ab bd de Q3
  · have cut : I.erase d = {a,b,c,e} := by
      ext y
      simp only [I,Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
      grind
    rw [cut]
    exact four ab bc ce Q2
  · have cut : I.erase e = {a,b,c,d} := by
      ext y
      simp only [I,Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
      grind
    rw [cut]
    exact four ab bc cd Q1


/-- A point in the three closed edge half-planes is a convex combination
with coefficients given by the three signed subtriangle areas. -/
theorem in_triangle {a b c p : Plane} (nz : area a b c ≠ 0)
    (h₁ : 0 ≤ area a b c * area b c p)
    (h₂ : 0 ≤ area a b c * area c a p)
    (h₃ : 0 ≤ area a b c * area a b p) :
    p ∈ convexHull ℝ ({a,b,c} : Set Plane) := by
  let weights : Fin 3 → ℝ := ![area b c p / area a b c,
    area c a p / area a b c,area a b p / area a b c]
  let pts : Fin 3 → Plane := ![a,b,c]
  have nonneg (u : ℝ) (h : 0 ≤ area a b c * u) : 0 ≤ u / area a b c := by
    rcases lt_or_gt_of_ne nz with neg | pos
    · exact div_nonneg_of_nonpos (nonpos_of_mul_nonneg_right h neg) neg.le
    · exact div_nonneg (nonneg_of_mul_nonneg_right h pos) pos.le
  have h₀ (i : Fin 3) (_ : i ∈ (Finset.univ : Finset (Fin 3))) : 0 ≤ weights i := by
    fin_cases i <;> first | exact nonneg _ h₁ | exact nonneg _ h₂ | exact nonneg _ h₃
  have hsum : ∑ i, weights i = 1 := by
    simp [Fin.sum_univ_three,weights]
    field_simp [nz]
    unfold area
    ring
  have hmem (i : Fin 3) (_ : i ∈ (Finset.univ : Finset (Fin 3))) :
      pts i ∈ convexHull ℝ ({a,b,c} : Set Plane) := by
    apply subset_convexHull
    fin_cases i <;> simp [pts]
  have eq : ∑ i, weights i • pts i = p := by
    rw [Fin.sum_univ_three]
    ext j
    change area b c p / area a b c * a j + area c a p / area a b c * b j +
      area a b p / area a b c * c j = p j
    fin_cases j
    · change area b c p / area a b c * a 0 + area c a p / area a b c * b 0 +
        area a b p / area a b c * c 0 = p 0
      field_simp [nz]
      unfold area
      ring
    · change area b c p / area a b c * a 1 + area c a p / area a b c * b 1 +
        area a b p / area a b c * c 1 = p 1
      field_simp [nz]
      unfold area
      ring
  exact eq ▸ (convex_convexHull ℝ _).sum_mem h₀ hsum hmem

theorem collinear_zero {a b c : Plane} (h : Collinear ℝ ({a,b,c} : Set Plane)) : area a b c = 0 := by
  obtain ⟨x,v,line⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp h
  obtain ⟨s,hs⟩ := line a (by simp)
  obtain ⟨t,ht⟩ := line b (by simp)
  obtain ⟨u,hu⟩ := line c (by simp)
  rw [hs,ht,hu]
  change (t*v 0+x 0-(s*v 0+x 0))*(u*v 1+x 1-(s*v 1+x 1)) -
    (t*v 1+x 1-(s*v 1+x 1))*(u*v 0+x 0-(s*v 0+x 0)) = 0
  ring

open OMA.S_opg_erdos_szekeres_conjecture

private def height : Fin 8 → ℤ := ![1,0,-20,-15,-2,-8,-7,21]
private def point (i : Fin 8) : Plane := WithLp.toLp 2 ![(i.val : ℝ),(height i : ℝ)]
private def detZ (i j k : Fin 8) : ℤ :=
  ((j.val:ℤ)-i.val)*(height k-height i) - (height j-height i)*((k.val:ℤ)-i.val)

private theorem area_int (i j k : Fin 8) : area (point i) (point j) (point k) = (detZ i j k : ℝ) := by
  unfold area detZ
  change ((j.val:ℝ)-i.val)*((height k:ℝ)-height i)-((height j:ℝ)-height i)*((k.val:ℝ)-i.val) = _
  push_cast
  rfl

private def witnessCode : ℕ → Fin 8 × Fin 8 × Fin 8 × Fin 8
  | 31 => (1,0,2,4)
  | 47 => (3,0,2,5)
  | 55 => (1,0,2,4)
  | 59 => (1,0,3,4)
  | 61 => (3,0,2,5)
  | 62 => (3,1,2,5)
  | 79 => (3,0,2,6)
  | 87 => (1,0,2,4)
  | 91 => (1,0,3,4)
  | 93 => (3,0,2,6)
  | 94 => (3,1,2,6)
  | 103 => (5,0,2,6)
  | 107 => (5,0,3,6)
  | 109 => (3,0,2,5)
  | 110 => (3,1,2,5)
  | 115 => (1,0,5,4)
  | 117 => (5,0,2,6)
  | 118 => (5,1,2,6)
  | 121 => (5,0,3,6)
  | 122 => (5,1,3,6)
  | 124 => (3,2,5,4)
  | 143 => (1,0,2,7)
  | 151 => (1,0,2,4)
  | 155 => (1,0,3,4)
  | 157 => (4,0,2,7)
  | 158 => (4,1,2,7)
  | 167 => (1,0,2,7)
  | 171 => (1,0,3,7)
  | 173 => (3,0,2,5)
  | 174 => (3,1,2,5)
  | 179 => (1,0,5,4)
  | 181 => (4,0,2,7)
  | 182 => (4,1,2,7)
  | 185 => (4,0,3,7)
  | 186 => (4,1,3,7)
  | 188 => (3,2,5,4)
  | 199 => (1,0,2,7)
  | 203 => (1,0,3,7)
  | 205 => (3,0,2,6)
  | 206 => (3,1,2,6)
  | 211 => (1,0,6,4)
  | 213 => (4,0,2,7)
  | 214 => (4,1,2,7)
  | 217 => (4,0,3,7)
  | 218 => (4,1,3,7)
  | 220 => (3,2,6,4)
  | 227 => (1,0,5,7)
  | 229 => (5,0,2,6)
  | 230 => (5,1,2,6)
  | 233 => (5,0,3,6)
  | 234 => (5,1,3,6)
  | 236 => (3,2,5,7)
  | 241 => (4,0,5,7)
  | 242 => (4,1,5,7)
  | 244 => (5,2,6,4)
  | 248 => (5,3,6,4)
  | _ => (0,0,0,0)

private theorem witness_correct : ∀ J : Finset (Fin 8), J.card = 5 →
    let (p,a,b,c) := witnessCode (∑ i ∈ J, 2^i.val)
    p ∈ J ∧ a ∈ J ∧ b ∈ J ∧ c ∈ J ∧ p ≠ a ∧ p ≠ b ∧ p ≠ c ∧
      0 < detZ a b c ∧ 0 < detZ a b p ∧ 0 < detZ b c p ∧ 0 < detZ c a p := by
  decide +kernel

private theorem no_line : ∀ i j k : Fin 8, i ≠ j → j ≠ k → i ≠ k → detZ i j k ≠ 0 := by decide +kernel

theorem eight_without_pentagon :
    ∃ S : Finset Plane, S.card = 8 ∧ IsGeneralPosition S ∧
      ∀ T ⊆ S, T.card = 5 → ¬ InConvexPosition T := by
  classical
  let S := Finset.univ.image point
  have inj : Function.Injective point := by
    intro i j eq
    have h := congrArg (fun x : Plane ↦ x 0) eq
    change (i.val:ℝ) = (j.val:ℝ) at h
    apply Fin.ext
    exact_mod_cast h
  refine ⟨S,by simp [S,Finset.card_image_of_injective _ inj],?_,?_⟩
  · intro a ha b hb c hc ab bc ac col
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hc
    have zero := collinear_zero col
    rw [area_int] at zero
    exact no_line i j k (mt (congrArg point) ab) (mt (congrArg point) bc) (mt (congrArg point) ac)
      (by exact_mod_cast zero)
  · intro T sub h5 cv
    obtain ⟨J,_,rfl⟩ := Finset.subset_image_iff.mp sub
    have card : J.card=5 := (Finset.card_image_of_injective _ inj).symm.trans h5
    have cert := witness_correct J card
    obtain ⟨p,a,b,c,hcode⟩ : ∃ p a b c, witnessCode (∑ i ∈ J, 2^i.val) = (p,a,b,c) := by
      obtain ⟨p,a,b,c⟩ := witnessCode (∑ i ∈ J, 2^i.val)
      exact ⟨p,a,b,c,rfl⟩
    rw [hcode] at cert
    obtain ⟨hp,ha,hb,hc,pa,pb,pc,pos,A,B,C⟩ := cert
    have posR {i j k : Fin 8} (h : 0 < detZ i j k) : 0 < area (point i) (point j) (point k) := by
      rw [area_int];exact_mod_cast h
    have within := in_triangle (posR pos).ne' (mul_nonneg (posR pos).le (posR B).le)
      (mul_nonneg (posR pos).le (posR C).le) (mul_nonneg (posR pos).le (posR A).le)
    apply cv (point p) (Finset.mem_image_of_mem _ hp)
    apply convexHull_mono (t := (↑((J.image point).erase (point p)) : Set Plane)) _ within
    rintro x (rfl|rfl|hx)
    · exact Finset.mem_erase.mpr ⟨inj.ne pa.symm,Finset.mem_image_of_mem _ ha⟩
    · exact Finset.mem_erase.mpr ⟨inj.ne pb.symm,Finset.mem_image_of_mem _ hb⟩
    · have eq : x = point c := hx
      rw [eq]
      exact Finset.mem_erase.mpr ⟨inj.ne pc.symm,Finset.mem_image_of_mem _ hc⟩

/-- Nine is the least sufficient number of planar points in general position
for convex pentagon containment. -/
theorem pentagon_threshold (m : ℕ) :
    (∀ S : Finset Plane, IsGeneralPosition S → m ≤ S.card →
      ∃ T ⊆ S, T.card = 5 ∧ InConvexPosition T) ↔ 9 ≤ m := by
  constructor
  · intro h
    by_contra! small
    obtain ⟨S,h8,gp,bad⟩ := eight_without_pentagon
    obtain ⟨T,sub,h5,cv⟩ := h S gp (by omega)
    exact bad T sub h5 cv
  · intro hm S gp hS
    exact five_of_nine NinePointOrder.pentagon S gp (hm.trans hS)

end PlanarOrder

theorem OMA.solution : OMA.R_opg_erdos_szekeres_conjecture_R2.H3 :=
  (PlanarOrder.pentagon_threshold 9).mpr (by decide)

import P7FD8.Check

private theorem r_810_812 : checkRange 810 3 = true := by decide +kernel
private theorem r_813_815 : checkRange 813 3 = true := by decide +kernel
private theorem r_816_818 : checkRange 816 3 = true := by decide +kernel
private theorem r_819_821 : checkRange 819 3 = true := by decide +kernel
private theorem r_822_824 : checkRange 822 3 = true := by decide +kernel
private theorem r_825_827 : checkRange 825 3 = true := by decide +kernel
private theorem r_828_830 : checkRange 828 3 = true := by decide +kernel
private theorem r_831_833 : checkRange 831 3 = true := by decide +kernel
private theorem r_834_836 : checkRange 834 3 = true := by decide +kernel
private theorem r_837_839 : checkRange 837 3 = true := by decide +kernel
private theorem r_840_842 : checkRange 840 3 = true := by decide +kernel
private theorem r_843_845 : checkRange 843 3 = true := by decide +kernel
private theorem r_846_848 : checkRange 846 3 = true := by decide +kernel
private theorem r_849_851 : checkRange 849 3 = true := by decide +kernel
private theorem r_852_854 : checkRange 852 3 = true := by decide +kernel

theorem slice_S07 (n : Nat) (h1 : 810 ≤ n) (h2 : n < 855) : checkRow n = true :=
  if h : n < 813 then checkRange_sound r_810_812 n (by omega) (by omega)
  else
  if h : n < 816 then checkRange_sound r_813_815 n (by omega) (by omega)
  else
  if h : n < 819 then checkRange_sound r_816_818 n (by omega) (by omega)
  else
  if h : n < 822 then checkRange_sound r_819_821 n (by omega) (by omega)
  else
  if h : n < 825 then checkRange_sound r_822_824 n (by omega) (by omega)
  else
  if h : n < 828 then checkRange_sound r_825_827 n (by omega) (by omega)
  else
  if h : n < 831 then checkRange_sound r_828_830 n (by omega) (by omega)
  else
  if h : n < 834 then checkRange_sound r_831_833 n (by omega) (by omega)
  else
  if h : n < 837 then checkRange_sound r_834_836 n (by omega) (by omega)
  else
  if h : n < 840 then checkRange_sound r_837_839 n (by omega) (by omega)
  else
  if h : n < 843 then checkRange_sound r_840_842 n (by omega) (by omega)
  else
  if h : n < 846 then checkRange_sound r_843_845 n (by omega) (by omega)
  else
  if h : n < 849 then checkRange_sound r_846_848 n (by omega) (by omega)
  else
  if h : n < 852 then checkRange_sound r_849_851 n (by omega) (by omega)
  else
  checkRange_sound r_852_854 n (by omega) (by omega)

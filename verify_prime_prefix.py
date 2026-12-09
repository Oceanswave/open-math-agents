from verify_reflected_group import replay
g,b,k=replay(['1','2','3'])
assert (len(g),max(g),b,k)==(206,8521,3533,439100)


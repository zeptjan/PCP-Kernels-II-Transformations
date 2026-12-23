"""Run from any directory with Python 3.10+ and Lean 4.26.0 (Lake)."""
from pathlib import Path
import subprocess,sys
if not __debug__: raise RuntimeError('Assertions must be enabled')
root=Path(__file__).resolve().parent/'Lean'
tests={'Stage8':['Checks/'+t+'.py' for t in ('chain','test','family','direct','additional','three','exact','walks')],
'Stage6-Lean':['Checks/match_nine.py','Checks/test_sink_pairs.py'],
'Stage7-Lean':['Checks/verify.py'],'Cloning':['Checks/review.py'],'Boundary':['check.py'],'Stage7-Stability':['Checks/test.py']}
if __name__=='__main__':
 for project,files in tests.items():
  d=root/project
  if '--python-only' not in sys.argv:
   subprocess.run(['lake','build'],cwd=d,check=True)
   subprocess.run(['lake','env','lean','Boundary.lean' if project=='Boundary' else 'Audit.lean'],cwd=d,check=True)
  for file in files:
   print(project,file,flush=True)
   subprocess.run([sys.executable,'-B',file],cwd=d,check=True)
 for file in ('reader_examples.py','Extension/reconstruct.py','Extension/challenges.py','Extension/combined.py','Extension/triangle_walk.py','Extension/size_audit.py','Extension/clique_check.py','Extension/middle_check.py','Seven-induced.py'):
   print('Review',file,flush=True)
   subprocess.run([sys.executable,'-B',file],cwd=root.parent/'Review',check=True)
 print('All requested checks passed.')

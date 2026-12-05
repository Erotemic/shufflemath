#!/usr/bin/env python3
"""Offline helper tests. Fake source declarations test plumbing, not Lean."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from prepare_probe import (MODULES, git, metadata, source_screen, candidate_history,
                           prepare, verify_manifest, root_metadata)


class PrepareProbeTest(unittest.TestCase):
    def test_pin_history_and_manifest_guard(self):
        with tempfile.TemporaryDirectory() as td:
            base=Path(td)
            repo=base/'upstream'; repo.mkdir()
            subprocess.run(['git','init','-q',str(repo)],check=True)
            def commit(msg):
                subprocess.run(['git','-C',str(repo),'add','.'],check=True)
                subprocess.run(['git','-C',str(repo),'-c','user.name=Test','-c',
                                'user.email=test@example.invalid','commit','-qm',msg],check=True)
                return git(repo,'rev-parse','HEAD')
            def manifest(pin):
                return {'packages':[{'name':'mathlib','rev':pin,'url':'https://github.com/leanprover-community/mathlib4'},
                                    {'name':'batteries','rev':'b'*40}]}
            old={'lean_toolchain':'leanprover/lean4:v4.34.0','mathlib_rev':'a'*40}
            (repo/'lean-toolchain').write_text(old['lean_toolchain']+'\n')
            (repo/'lake-manifest.json').write_text(json.dumps(manifest(old['mathlib_rev'])))
            first=commit('old pins without API')
            self.assertTrue(source_screen(repo,first))
            for module,names in MODULES.items():
                path=repo/(module.replace('.','/')+'.lean'); path.parent.mkdir(parents=True,exist_ok=True)
                path.write_text('\n'.join('theorem '+n+' : True := trivial' for n in names)+'\n')
            compatible=commit('APIs land')
            self.assertEqual(source_screen(repo,compatible),[])
            (repo/'lean-toolchain').write_text('leanprover/lean4:v4.37.0-rc1\n')
            (repo/'lake-manifest.json').write_text(json.dumps(manifest('c'*40)))
            newer=commit('new pins')
            self.assertIn(compatible,list(candidate_history(repo,newer,8)))
            self.assertNotEqual(metadata(repo,newer)['mathlib_rev'],old['mathlib_rev'])
            plan=metadata(repo,compatible)
            out=base/'probe'; prepare(out,plan,old)
            self.assertTrue(json.loads((out/'dependency-plan.json').read_text())['exact_compatibility'])
            self.assertIn(compatible,(out/'lakefile.lean').read_text())
            self.assertIn('#check ProbabilityTheory.Kernel.ofPMF',(out/'Smoke.lean').read_text())
            resolved=manifest(old['mathlib_rev']); resolved['packages'].append({'name':'TauCeti','rev':compatible})
            (out/'lake-manifest.json').write_text(json.dumps(resolved))
            verify_manifest(out)
            self.assertEqual(root_metadata(out),old)
            resolved['packages'][0]['rev']='d'*40
            (out/'lake-manifest.json').write_text(json.dumps(resolved))
            with self.assertRaises(SystemExit): verify_manifest(out)
            with self.assertRaises(FileExistsError): prepare(out,plan,old)

if __name__=='__main__':
    unittest.main()

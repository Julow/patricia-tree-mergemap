(lang dune 3.20)

(name patricia-tree-mergemap)

(generate_opam_files)

(package
 (name patricia-tree-mergemap)
 (depends
  patricia-tree
  (qcheck
   (and
    (> 0.90)
    :with-test))))

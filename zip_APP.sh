ZIP=../CompCert_chamois_APP.zip
git clean -dfx .
rm -f $ZIP
zip -r $ZIP . -x '.git/*' -x 'kvx/*' -x 'test/c/*' -x 'test/monniaux/*' -x 'test/c/*' -x 'test/spass/*' -x 'test/raytracer/*'
